# Petersen's Theorem (1891) in Lean 4

A standalone, sorry-free Lean 4 (`v4.35.0-rc2`) formalization proving `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen` from [`FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean): every finite bridgeless cubic graph has a perfect matching.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```
