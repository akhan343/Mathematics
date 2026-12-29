"""Compare the saved dense-minor transcripts, ignoring timings.

This audits records. Use check.sh integer for actual determinant evaluation.
To compare a new replay to the distributed data, use --directory build/recheck.
"""
import argparse
from pathlib import Path

# short description, expected count, first log, integer log, new replay file
groups = [
    ('six-step', 36, 'verify-six', 'verify-six-integer', 'six'),
    ('cubic anchors', 9, 'verify-anchor-integer', 'verify-anchor-integer', 'anchor'),
    ('cubic cells', 2857, 'verify-cells', 'verify-cells-integer', 'cells'),
    ('cubic supplement', 129, 'verify', 'verify-cubic-integer', 'cubic'),
    ('quartic supplement', 57, 'verify-quartic', 'verify-quartic-integer', 'quartic'),
    ('ordinary supplement', 62, 'finite-verify', 'finite-integer', 'finite'),
    ('mixed quartics', 3262, 'verify-mixed', 'verify-mixed-integer', 'mixed'),
    ('quintic trace', 26, 'verify-quintic', 'verify-quintic-integer', 'trace'),
    ('signed quintics', 7055, 'verify-quintic-signed', 'verify-quintic-signed-integer', 'signed')
]


def read(file, count):
    data = {}
    seconds = 0.
    with file.open() as f:
        for line in f:
            if not line.startswith('OK '):
                continue
            _, name, *items = line.split()
            fields = dict(item.split('=', 1) for item in items)
            if len(fields) != len(items) or name in data:
                raise ValueError(f'duplicate in {file} for {name}')
            seconds += float(fields.pop('seconds'))
            order, det = int(fields['order']), int(fields['det'])
            with Path(name).open() as record:
                header = list(map(int,record.readline().split()))
            if order < 1 or not 0 < det < 251 or header[-2:] != [order,det]:
                raise ValueError(f'invalid header for {name}')
            data[name] = fields
    if len(data) != count:
        raise ValueError(f'{file} reports {len(data)} entries, expected {count}')
    return data, seconds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path)
    args = parser.parse_args()
    union = set()
    total = 0
    for title,count,first,second,local in groups:
        reference,_ = read(Path('logs',first+'.log'),count)
        file = (args.directory / (local+'.log') if args.directory is not None
                else Path('logs',second+'.log'))
        observed,seconds = read(file,count)
        if observed != reference:
            raise ValueError(f'replays disagree for {title}')
        size = max(int(fields['order']) for fields in observed.values())
        print(title, len(observed), 'maximum', size, 'summed seconds', round(seconds,2))
        total += len(observed)
        union.update(observed)
    print('Records agree', total, 'entries for', len(union), 'distinct files')


if __name__ == '__main__':
    main()
