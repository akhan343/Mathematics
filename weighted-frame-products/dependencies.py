"""Compare local git checkouts with the commits in the Lake manifest."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent


def git(repo, *args):
    return subprocess.check_output(['git', '--no-optional-locks', *args],
                                   cwd=repo, text=True).strip()


if __name__ == '__main__':
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    for item in manifest['packages']:
        name = item['name']
        repo = ROOT / manifest['packagesDir'] / name
        if item['type'] != 'git' or Path(git(repo, 'rev-parse', '--show-toplevel')).resolve() != repo.resolve():
            raise ValueError(f'Expected a git dependency at {repo}')
        head = git(repo, 'rev-parse', 'HEAD')
        if head != item['rev']:
            raise ValueError(f'{name} expected {item["rev"]} but found {head}')
        if git(repo, 'status', '--porcelain', '--untracked-files=no'):
            raise ValueError(f'{name} has edits to tracked files')
        print(f'{name} {head} matches manifest and tracked tree is clean')

