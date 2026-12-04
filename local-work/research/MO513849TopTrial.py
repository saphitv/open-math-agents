from pathlib import Path
d=Path('.oma/work')
s=(d/'MO513849Defs.part').read_text()+'''
axiom antichain_good {k : ℕ} (hk : 0 < k) (S : Finset (Word k)) (hS : ∀ u ∈ S, ∀ v ∈ S, palette u ≠ palette v → ¬ palette u ⊆ palette v) : Good 3 k S.card
axiom layer_card (k t : ℕ) : Nat.card (layer k t) = k.choose t * 2 ^ (k-t)
axiom exists_large_layer (k : ℕ) : ∃ t ≤ k, 3 ^ k ≤ (k+1) * Nat.card (layer k t)
'''
(d/'MO513849TopTrial.lean').write_text(s+(d/'MO513849Top.part').read_text()+'\nend PaletteRamsey\n')
