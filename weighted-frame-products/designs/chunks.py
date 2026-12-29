"""Generate bounded kernel checks linked by Bits.extendCheck."""
def slices(name, fn, n, size):
    out=[f'def {name}Row : ℕ → Bool := {fn}', f'theorem {name}0 : Bits.check 0 {name}Row := rfl']
    for i in range(0,n,size):
        step = min(n-i,size)
        out.append(f'theorem {name}Part{i} : Bits.slice {name}Row {i} {step} := by decide +kernel')
        out.append(f'theorem {name}{i+step} : Bits.check {i+step} {name}Row :=\n  @Bits.extendCheck {name}Row {i} {step} {name}{i} {name}Part{i}')
    return '\n'.join(out)
