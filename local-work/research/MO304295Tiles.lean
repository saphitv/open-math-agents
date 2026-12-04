import Mathlib

namespace APPacking
open Finset

def ap (a d t : ℕ) : Finset ℕ := (range t).image (fun j => a + j*d)

def IsBlock (t : ℕ) (b : Finset ℕ) : Prop :=
  ∃ a d l : ℕ, 0 < d ∧ t ≤ l ∧ b = ap a d l

def Valid (n t : ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = range n ∧ ∀ b ∈ P, IsBlock t b

def tileScale (t : ℕ) (b : Finset ℕ) : Finset ℕ := b.image ((t + 1) * ·)

def tileFiller (t : ℕ) (P : Finset (Finset ℕ)) (i : ℕ) : Finset ℕ :=
  if i ∈ P.biUnion id then ap ((t+1)*i+1) 1 t else ap ((t+1)*i) 1 (t+1)

def tile (N t : ℕ) (P : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  P.image (tileScale t) ∪ (range N).image (tileFiller t P)

private theorem tile_cell {w i x : ℕ} (hw : 0 < w) :
    x / w = i ↔ w * i ≤ x ∧ x < w * (i+1) := by
  have h₁ := @Nat.le_div_iff_mul_le w i x hw
  have h₂ := @Nat.div_lt_iff_lt_mul w x (i+1) hw
  rw [Nat.mul_comm w i, Nat.mul_comm w (i+1)]
  omega

private theorem tile_mem_interval {a l x : ℕ} :
    x ∈ ap a 1 l ↔ a ≤ x ∧ x < a+l := by
  simp only [ap, mem_image, mem_range, Nat.mul_one]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · rintro ⟨hl,hu⟩
    exact ⟨x-a, by omega, by omega⟩

private theorem mem_tile_filler {t i x : ℕ} {P : Finset (Finset ℕ)} :
    x ∈ tileFiller t P i ↔ x/(t+1) = i ∧ (i ∈ P.biUnion id → x ≠ (t+1)*i) := by
  rw [tile_cell (show 0 < t+1 by omega), Nat.mul_succ (t+1) i]
  by_cases h : i ∈ P.biUnion id <;> simp [tileFiller, h, tile_mem_interval]
  omega

private theorem tile_scale_injective (t : ℕ) : Function.Injective (tileScale t) := by
  exact Finset.image_injective (fun _ _ h => Nat.mul_left_cancel (Nat.succ_pos t) h)

private theorem tile_scale_block {t : ℕ} {b : Finset ℕ} (h : IsBlock t b) :
    IsBlock t (tileScale t b) := by
  obtain ⟨a,d,l,hd,hl,rfl⟩ := h
  refine ⟨(t+1)*a,(t+1)*d,l,Nat.mul_pos (Nat.succ_pos _) hd,hl,?_⟩
  unfold tileScale ap
  rw [image_image]
  congr 1
  funext j
  dsimp
  ring

private theorem tile_filler_block (t : ℕ) (P : Finset (Finset ℕ)) (i : ℕ) :
    IsBlock t (tileFiller t P i) := by
  by_cases h : i ∈ P.biUnion id
  · exact ⟨_,1,t,by decide,le_rfl,if_pos h⟩
  · exact ⟨_,1,t+1,by decide,Nat.le_succ _,if_neg h⟩

private theorem mem_tile {N t : ℕ} {P : Finset (Finset ℕ)} {b : Finset ℕ} :
    b ∈ tile N t P ↔ (∃ c ∈ P, tileScale t c = b) ∨
      (∃ i < N, tileFiller t P i = b) := by
  simp [tile]

private theorem tile_scale_filler_disjoint {t : ℕ} {P : Finset (Finset ℕ)} {b : Finset ℕ}
    (hb : b ∈ P) (i : ℕ) : Disjoint (tileScale t b) (tileFiller t P i) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨hji,hne⟩ := mem_tile_filler.mp hy
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hji
  subst i
  exact hne (mem_biUnion.mpr ⟨b,hb,hj⟩) rfl

private theorem tile_pairwise {N t : ℕ} {P : Finset (Finset ℕ)}
    (hd : (P : Set (Finset ℕ)).PairwiseDisjoint id) :
    (tile N t P : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro u hu v hv huv
  rcases mem_tile.mp hu with ⟨b,hb,rfl⟩ | ⟨i,_,rfl⟩ <;>
    rcases mem_tile.mp hv with ⟨c,hc,rfl⟩ | ⟨j,_,rfl⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,heq⟩ := mem_image.mp hy
    have hqp : q = p := Nat.mul_left_cancel (Nat.succ_pos t) heq
    have hbc : b ≠ c := fun hh => huv (congrArg (tileScale t) hh)
    exact disjoint_left.mp (hd hb hc hbc) hp (hqp ▸ hq)
  · exact tile_scale_filler_disjoint hb j
  · exact (tile_scale_filler_disjoint hc i).symm
  · apply disjoint_left.mpr
    intro x hx hy
    have hij := (mem_tile_filler.mp hx).1.symm.trans (mem_tile_filler.mp hy).1
    exact huv (congrArg (tileFiller t P) hij)

private theorem tile_union {N t : ℕ} {P : Finset (Finset ℕ)}
    (hb : ∀ b ∈ P, b ⊆ range N) :
    (tile N t P).biUnion id = range ((t+1)*N) := by
  ext x
  rw [mem_biUnion,mem_range]
  constructor
  · rintro ⟨b,hb',hx⟩
    rcases mem_tile.mp hb' with ⟨c,hc,rfl⟩ | ⟨i,hi,rfl⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact Nat.mul_lt_mul_of_pos_left (mem_range.mp (hb c hc hj)) (Nat.succ_pos t)
    · have h := (mem_tile_filler.mp hx).1
      have hq : x/(t+1) < N := h.trans_lt hi
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mp hq
  · intro hx
    let i := x/(t+1)
    have hi : i < N := (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mpr (by simpa [Nat.mul_comm] using hx)
    by_cases h : i ∈ P.biUnion id ∧ x = (t+1)*i
    · obtain ⟨b,hb',hj⟩ := mem_biUnion.mp h.1
      have he := h.2
      exact ⟨tileScale t b,mem_tile.mpr (.inl ⟨b,hb',rfl⟩),
        mem_image.mpr ⟨i,hj,he.symm⟩⟩
    · exact ⟨tileFiller t P i,mem_tile.mpr (.inr ⟨i,hi,rfl⟩),
        mem_tile_filler.mpr ⟨rfl,fun h₁ h₂ => h ⟨h₁,h₂⟩⟩⟩

theorem tile_valid {N t : ℕ} {P : Finset (Finset ℕ)} (_ht : 2 ≤ t)
    (hd : (P : Set (Finset ℕ)).PairwiseDisjoint id)
    (hb : ∀ b ∈ P, b ⊆ range N) (ha : ∀ b ∈ P, IsBlock t b) :
    Valid ((t+1)*N) t (tile N t P) := by
  refine ⟨tile_pairwise hd,tile_union hb,?_⟩
  intro b h
  rcases mem_tile.mp h with ⟨c,hc,rfl⟩ | ⟨i,_,rfl⟩
  · exact tile_scale_block (ha c hc)
  · exact tile_filler_block t P i

private theorem tile_filler_ne_scale {t : ℕ} (ht : 2 ≤ t) (P : Finset (Finset ℕ)) (i : ℕ)
    (b : Finset ℕ) : tileFiller t P i ≠ tileScale t b := by
  intro he
  have hq : ((t+1)*i+1)/(t+1) = i := by
    rw [tile_cell (show 0 < t+1 by omega), Nat.mul_succ (t+1) i]
    omega
  have hm : (t+1)*i+1 ∈ tileFiller t P i := mem_tile_filler.mpr ⟨hq,by omega⟩
  rw [he] at hm
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  change (t+1)*j = (t+1)*i+1 at hj
  rw [← hj,Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hq
  subst j
  omega

theorem tile_injective (N : ℕ) {t : ℕ} (ht : 2 ≤ t) : Function.Injective (tile N t) := by
  have recover (P : Finset (Finset ℕ)) (b : Finset ℕ) :
      tileScale t b ∈ tile N t P ↔ b ∈ P := by
    constructor
    · intro h
      rcases mem_tile.mp h with ⟨c,hc,he⟩ | ⟨i,_,he⟩
      · exact tile_scale_injective t he ▸ hc
      · exact False.elim (tile_filler_ne_scale ht P i b he)
    · exact fun h => mem_tile.mpr (.inl ⟨b,h,rfl⟩)
  intro P Q he
  ext b
  rw [← recover P, ← recover Q, he]

end APPacking
