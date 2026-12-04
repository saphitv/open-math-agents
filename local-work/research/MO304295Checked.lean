import Mathlib

/-!
# Counting partitions into long arithmetic progressions

The interval is numbered from zero. Translating by one gives the usual set from one to n.
Source: https://mathoverflow.net/questions/304295
-/
namespace APPacking
open Finset

def ap (a d t : ℕ) : Finset ℕ := (range t).image (fun j => a+j*d)

def IsBlock (t : ℕ) (b : Finset ℕ) : Prop :=
  ∃ a d l : ℕ, 0 < d ∧ t ≤ l ∧ b = ap a d l

def Valid (n t : ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = range n ∧ ∀ b ∈ P, IsBlock t b

noncomputable def partitions (n t : ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact ((range n).powerset.powerset).filter (Valid n t)

theorem mem_partitions {n t : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ partitions n t ↔ Valid n t P := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun b hb => mem_powerset.mpr ?_),h⟩
    intro x hx
    rw [← h.2.1]
    exact mem_biUnion.mpr ⟨b,hb,hx⟩

def choices (t m a : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Ico m (2*m)).filter fun d => Disjoint (ap a d t) F

theorem mem_choices {t m a d : ℕ} {F : Finset ℕ} :
    d ∈ choices t m a F ↔ d ∈ Ico m (2*m) ∧ Disjoint (ap a d t) F :=
  mem_filter

theorem many_choices {t m a : ℕ} {F : Finset ℕ} (ha : a ∉ F) :
    m - t*F.card ≤ (choices t m a F).card := by
  let bad := (Ico m (2*m)).filter fun d => ¬Disjoint (ap a d t) F
  let slope (p : ℕ × ℕ) := (p.2 - a) / p.1
  have hcover : bad ⊆ ((range t) ×ˢ F).image slope := by
    intro d hd
    obtain ⟨x, hx, hxF⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hd).2
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have hjpos : 0 < j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      exact ha (by simpa [hj0] using hxF)
    exact mem_image.mpr ⟨(j, a+j*d), mk_mem_product hj hxF, by
      simp [slope, Nat.mul_div_cancel_left d hjpos]⟩
  have hbad : bad.card ≤ t*F.card := calc
    bad.card ≤ (((range t) ×ˢ F).image slope).card := card_le_card hcover
    _ ≤ ((range t) ×ˢ F).card := card_image_le
    _ = t*F.card := by simp
  have hsum : (choices t m a F).card + bad.card = (Ico m (2*m)).card :=
    card_filter_add_card_filter_not _
  rw [Nat.card_Ico] at hsum
  omega


def paths (next : ℕ → List ℕ → Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | i + 1 => (paths next i).biUnion (fun l => (next i l).image (fun d => d :: l))

theorem path_succ_iff (next : ℕ → List ℕ → Finset ℕ) (i : ℕ) (l : List ℕ) :
    l ∈ paths next (i + 1) ↔ ∃ a ∈ paths next i, ∃ d ∈ next i a, l = d :: a := by
  simp only [paths, mem_biUnion, mem_image, eq_comm]

theorem length_of_path (next : ℕ → List ℕ → Finset ℕ) (i : ℕ) (l : List ℕ)
    (hl : l ∈ paths next i) : l.length = i := by
  induction i generalizing l with
  | zero =>
    simpa [paths] using hl
  | succ i ih =>
    obtain ⟨a, ha, d, _, rfl⟩ := (path_succ_iff next i l).mp hl
    simp [ih a ha]

theorem paths_card_lower (next : ℕ → List ℕ → Finset ℕ) (r k : ℕ)
    (hnext : ∀ i < k, ∀ l ∈ paths next i, r ≤ (next i l).card) :
    r ^ k ≤ (paths next k).card := by
  induction k with
  | zero => simp [paths]
  | succ k ih =>
    have hprev := ih (fun i hi => hnext i (by omega))
    have hdisj : (↑(paths next k) : Set (List ℕ)).PairwiseDisjoint
        (fun l => (next k l).image (fun d => d :: l)) := by
      intro l _ a _ hne
      apply Finset.disjoint_left.mpr
      intro x hx hxa
      obtain ⟨d, _, rfl⟩ := mem_image.mp hx
      obtain ⟨e, _, he⟩ := mem_image.mp hxa
      exact hne (List.cons.inj he).2.symm
    calc
      r ^ (k + 1) = r ^ k * r := pow_succ _ _
      _ ≤ (paths next k).card * r := Nat.mul_le_mul_right r hprev
      _ = ∑ _l ∈ paths next k, r := by simp
      _ ≤ ∑ l ∈ paths next k, (next k l).card :=
        Finset.sum_le_sum (hnext k (by omega))
      _ = (paths next (k + 1)).card := by
        rw [paths, card_biUnion hdisj]
        apply Finset.sum_congr rfl
        intro l hl
        symm
        exact card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)


def blocks (t : ℕ) : List ℕ → Finset (Finset ℕ)
  | [] => ∅
  | d :: l => insert (ap l.length d t) (blocks t l)

def used (t : ℕ) (l : List ℕ) := (blocks t l).biUnion id
def extend (t m i : ℕ) (l : List ℕ) := choices t m i (used t l)

private theorem mem_ap' {x a d t : ℕ} : x ∈ ap a d t ↔ ∃ j < t, a+j*d=x := by
  simp [ap]

private theorem ap_start {a d t : ℕ} (ht : 0 < t) : a ∈ ap a d t :=
  mem_ap'.mpr ⟨0, ht, by simp⟩

private theorem ap_start_eq {a b d e t : ℕ} (ht : 0 < t) (h : ap a d t = ap b e t) : a = b := by
  have ha : a ∈ ap b e t := h ▸ ap_start ht
  have hb : b ∈ ap a d t := h.symm ▸ ap_start ht
  obtain ⟨i,_,hi⟩ := mem_ap'.mp ha
  obtain ⟨j,_,hj⟩ := mem_ap'.mp hb
  omega

private theorem ap_unique_slope {a d e t : ℕ} (ht : 2 ≤ t) (hd : 0 < d) (he : 0 < e)
    (h : ap a d t = ap a e t) : d = e := by
  have le_of_eq {u v : ℕ} (hu : 0 < u) (hab : ap a u t = ap a v t) : v ≤ u := by
    have hm : a+u ∈ ap a u t := mem_ap'.mpr ⟨1,by omega,by simp⟩
    rw [hab] at hm
    obtain ⟨j,_,hj⟩ := mem_ap'.mp hm
    have jpos : 1 ≤ j := by
      cases j with
      | zero => simp at hj; omega
      | succ j => omega
    have := Nat.mul_le_mul_right v jpos
    simp at this
    omega
  exact le_antisymm (le_of_eq he h.symm) (le_of_eq hd h)

private theorem used_card (t : ℕ) (l : List ℕ) : (used t l).card ≤ t*l.length := by
  induction l with
  | nil => simp [used,blocks]
  | cons d l ih =>
    have hc : (ap l.length d t).card ≤ t := (card_image_le).trans (card_range t).le
    change ((insert _ (blocks t l)).biUnion id).card ≤ _
    rw [biUnion_insert]
    calc
      _ ≤ (ap l.length d t).card + (used t l).card := card_union_le _ _
      _ ≤ t + t*l.length := Nat.add_le_add hc ih
      _ = _ := by simp [Nat.mul_succ, Nat.add_comm]

private theorem path_data {t m i : ℕ} {l : List ℕ} (hl : l ∈ paths (extend t m) i) :
    l.length = i ∧ (blocks t l : Set (Finset ℕ)).PairwiseDisjoint id ∧
    ∀ b ∈ blocks t l, ∃ a < i, ∃ d, m ≤ d ∧ d < 2*m ∧ b = ap a d t := by
  induction i generalizing l with
  | zero =>
    have hh : l = [] := by simpa [paths] using hl
    subst l
    simp [blocks]
  | succ i ih =>
    obtain ⟨u,hu,d,hd,rfl⟩ := (path_succ_iff _ _ _).mp hl
    obtain ⟨hlen,hdis,hblocks⟩ := ih hu
    have hchoice : d ∈ Ico m (2*m) ∧ Disjoint (ap i d t) (used t u) := mem_filter.mp hd
    refine ⟨by simp [hlen], ?_, ?_⟩
    · rw [blocks, Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hdis, ?_⟩
      intro b hb _
      rw [hlen]
      apply Disjoint.mono_right _ hchoice.2
      exact fun x hx => mem_biUnion.mpr ⟨b,hb,hx⟩
    · intro b hb
      rcases mem_insert.mp hb with h | h
      · exact ⟨i,by omega,d,(mem_Ico.mp hchoice.1).1,(mem_Ico.mp hchoice.1).2,by simpa [hlen] using h⟩
      · obtain ⟨a,ha,e,hm,he,hb⟩ := hblocks b h
        exact ⟨a,by omega,e,hm,he,hb⟩

private theorem start_fresh {t m i : ℕ} {l : List ℕ} (hl : l ∈ paths (extend t m) i)
    (hi : i < m) : i ∉ used t l := by
  intro h
  obtain ⟨b,hb,hx⟩ := mem_biUnion.mp h
  obtain ⟨a,ha,d,hd,_,rfl⟩ := (path_data hl).2.2 b hb
  obtain ⟨j,_,hj⟩ := mem_ap'.mp hx
  cases j with
  | zero => simp_all
  | succ j => rw [Nat.succ_mul] at hj; omega

private theorem fresh_count {t m k : ℕ} (hk : t*t*k+k ≤ m) :
    k^k ≤ (paths (extend t m) k).card := by
  apply paths_card_lower
  intro i hi l hl
  have hi' : i < m := by omega
  have hc := many_choices (t:=t) (m:=m) (start_fresh hl hi')
  have hcard := used_card t l
  rw [(path_data hl).1] at hcard
  have hle := Nat.mul_le_mul_left t (hcard.trans (Nat.mul_le_mul_left t hi.le))
  change k ≤ (choices t m i (used t l)).card
  rw [← Nat.mul_assoc] at hle
  omega

private theorem next_block_new {t m i : ℕ} {l : List ℕ} (hl : l ∈ paths (extend t m) i)
    (ht : 0 < t) (d : ℕ) : ap i d t ∉ blocks t l := by
  intro h
  obtain ⟨a,ha,e,_,_,hblk⟩ := (path_data hl).2.2 _ h
  have := ap_start_eq ht hblk
  omega

private theorem blocks_inj {t m i : ℕ} (ht : 2 ≤ t) (hm : 0 < m) :
    Set.InjOn (blocks t) (paths (extend t m) i : Set (List ℕ)) := by
  intro l hl u hu heq
  induction i generalizing l u with
  | zero =>
    have ha : l = [] := by simpa [paths] using hl
    have hb : u = [] := by simpa [paths] using hu
    exact ha.trans hb.symm
  | succ i ih =>
    obtain ⟨v,hv,d,hd,rfl⟩ := (path_succ_iff _ _ _).mp hl
    obtain ⟨w,hw,e,he,rfl⟩ := (path_succ_iff _ _ _).mp hu
    have hvlen := (path_data hv).1
    have hwlen := (path_data hw).1
    simp only [blocks,hvlen,hwlen] at heq
    have hh : ap i d t ∈ insert (ap i e t) (blocks t w) := heq ▸ mem_insert_self ..
    have same := (mem_insert.mp hh).resolve_right (next_block_new hw (by omega) d)
    have hd' := (mem_Ico.mp (mem_choices.mp hd).1).1
    have he' := (mem_Ico.mp (mem_choices.mp he).1).1
    have hde := ap_unique_slope ht (by omega : 0 < d) (by omega : 0 < e) same
    subst e
    have htail := congrArg (fun s : Finset (Finset ℕ) => s.erase (ap i d t)) heq
    simp only [erase_insert (next_block_new hv (by omega) d),
      erase_insert (next_block_new hw (by omega) d)] at htail
    exact congrArg (List.cons d) (ih hv hw htail)

private theorem blocks_bound {t m k : ℕ} {l : List ℕ} (hl : l ∈ paths (extend t m) k)
    (hm : k ≤ m) : ∀ b ∈ blocks t l, b ⊆ range ((2*t+1)*m) := by
  intro b hb x hx
  obtain ⟨a,ha,d,_,hd,rfl⟩ := (path_data hl).2.2 b hb
  obtain ⟨j,hj,rfl⟩ := mem_ap'.mp hx
  have hmul := Nat.mul_le_mul hj.le hd.le
  apply mem_range.mpr
  nlinarith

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

theorem partitions_pad {s n t : ℕ} (ht : 0 < t) (hn : s+t ≤ n) :
    (partitions s t).card ≤ (partitions n t).card := by
  classical
  let tail := Ico s n
  have tail_block : IsBlock t tail := by
    refine ⟨s, 1, n-s, by decide, by omega, ?_⟩
    ext x
    simp only [tail, mem_Ico, ap, mem_image, mem_range, Nat.mul_one]
    constructor
    · intro hx
      exact ⟨x-s, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have below {P : Finset (Finset ℕ)} (h : Valid s t P) {b x} (hb : b ∈ P) (hx : x ∈ b) :
      x < s := by
    apply mem_range.mp
    rw [← h.2.1]
    exact mem_biUnion.mpr ⟨b, hb, hx⟩
  have fresh {P : Finset (Finset ℕ)} (hP : P ∈ partitions s t) : tail ∉ P := by
    intro hb
    have hs : s ∈ tail := mem_Ico.mpr ⟨le_rfl, by omega⟩
    exact (lt_irrefl s) (below (mem_partitions.mp hP) hb hs)
  apply card_le_card_of_injOn (insert tail)
  · intro P hP
    have h := mem_partitions.mp hP
    apply mem_partitions.mpr
    refine ⟨?_, ?_, ?_⟩
    · rw [coe_insert]
      apply h.1.insert
      intro b hb _
      apply Finset.disjoint_left.mpr
      intro x hx hxb
      exact (not_lt_of_ge (mem_Ico.mp hx).1) (below h hb hxb)
    · rw [biUnion_insert, h.2.1]
      ext x
      simp only [id_eq, mem_union, tail, mem_Ico, mem_range]
      omega
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact tail_block
      · exact h.2.2 b hb
  · intro P hP Q hQ hPQ
    simpa only [erase_insert (fresh hP), erase_insert (fresh hQ)] using
      congrArg (fun R : Finset (Finset ℕ) => R.erase tail) hPQ

theorem partitions_upper {n t : ℕ} (ht : 0 < t) : (partitions n t).card ≤ n ^ n := by
  classical
  let Part := {P // P ∈ partitions n t}
  have valid (P : Part) : Valid n t P.val := mem_partitions.mp P.property
  have inside (P : Part) {b : Finset ℕ} (hb : b ∈ P.val) {x : ℕ} (hx : x ∈ b) :
      x < n := by
    apply mem_range.mp
    rw [← (valid P).2.1]
    exact mem_biUnion.mpr ⟨b, hb, hx⟩
  have common (P : Part) {a b : Finset ℕ} (ha : a ∈ P.val) (hb : b ∈ P.val)
      {x : ℕ} (hxa : x ∈ a) (hxb : x ∈ b) : a = b := by
    by_contra hne
    exact Finset.disjoint_left.mp ((valid P).1 ha hb hne) hxa hxb
  have covered (P : Part) (x : Fin n) : ∃ b ∈ P.val, x.val ∈ b := by
    have hx : x.val ∈ range n := mem_range.mpr x.isLt
    rw [← (valid P).2.1] at hx
    exact mem_biUnion.mp hx
  let block (P : Part) (x : Fin n) := (covered P x).choose
  have spec (P : Part) (x : Fin n) : block P x ∈ P.val ∧ x.val ∈ block P x :=
    (covered P x).choose_spec
  let rep (b : Finset ℕ) := if h : b.Nonempty then b.min' h else 0
  have rep_mem (P : Part) (x : Fin n) : rep (block P x) ∈ block P x := by
    have hn : (block P x).Nonempty := ⟨x.val, (spec P x).2⟩
    simpa [rep, hn] using (block P x).min'_mem hn
  let encode (P : Part) (x : Fin n) : Fin n :=
    ⟨rep (block P x), inside P (spec P x).1 (rep_mem P x)⟩
  have encode_iff (P : Part) (x y : Fin n) :
      encode P x = encode P y ↔ block P x = block P y := by
    constructor
    · intro h
      have hy : rep (block P x) ∈ block P y := by
        change (encode P x).val ∈ block P y
        rw [h]
        exact rep_mem P y
      exact common P (spec P x).1 (spec P y).1 (rep_mem P x) hy
    · intro h
      exact Fin.ext (congrArg rep h)
  let fiber (f : Fin n → Fin n) (x : Fin n) :=
    ((univ : Finset (Fin n)).filter (fun y => f y = f x)).image Fin.val
  have fiber_eq (P : Part) (x : Fin n) : fiber (encode P) x = block P x := by
    ext k
    constructor
    · intro hk
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
      rw [← (encode_iff P y x).mp (mem_filter.mp hy).2]
      exact (spec P y).2
    · intro hk
      let y : Fin n := ⟨k, inside P (spec P x).1 hk⟩
      have heq := common P (spec P y).1 (spec P x).1 (spec P y).2 hk
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, (encode_iff P y x).mpr heq⟩, rfl⟩
  have decode (P : Part) : univ.image (fiber (encode P)) = P.val := by
    ext b
    constructor
    · intro hb
      obtain ⟨x, _, rfl⟩ := mem_image.mp hb
      rw [fiber_eq]
      exact (spec P x).1
    · intro hb
      obtain ⟨a, d, l, _, hl, h⟩ := (valid P).2.2 b hb
      have ha : a ∈ b := by
        rw [h]
        exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
      let x : Fin n := ⟨a, inside P hb ha⟩
      exact mem_image.mpr ⟨x, mem_univ _, (fiber_eq P x).trans
        (common P (spec P x).1 hb (spec P x).2 ha)⟩
  have inj : Function.Injective encode := by
    intro P Q h
    apply Subtype.ext
    rw [← decode P, ← decode Q, h]
  simpa [Part] using Fintype.card_le_of_injective encode inj

/-- At least k^k different partitions fit in the explicit construction. -/
theorem packing_lower (t k : ℕ) (ht : 2 ≤ t) :
    k^k ≤ (partitions ((t+1)*((2*t+1)*((t*t+1)*k))) t).card := by
  classical
  by_cases hk : k = 0
  · subst k
    simp only [Nat.mul_zero, Nat.pow_zero]
    apply card_pos.mpr
    refine ⟨∅,mem_partitions.mpr ?_⟩
    simp [Valid]
  let m := (t*t+1)*k
  let N := (2*t+1)*m
  have hkm : k ≤ m := by dsimp [m]; nlinarith
  have hm : 0 < m := by omega
  have hcount : k^k ≤ (paths (extend t m) k).card := fresh_count (by dsimp [m]; nlinarith)
  apply hcount.trans
  apply card_le_card_of_injOn (fun l => tile N t (blocks t l))
  · intro l hl
    apply mem_partitions.mpr
    apply tile_valid ht (path_data hl).2.1 (blocks_bound hl hkm)
    intro b hb
    obtain ⟨a,_,d,hd,_,h⟩ := (path_data hl).2.2 b hb
    exact ⟨a,d,t,by omega,le_rfl,h⟩
  · intro a ha b hb heq
    exact blocks_inj ht hm ha hb (tile_injective N ht heq)

def cost (t : ℕ) : ℕ := (t+1)*(2*t+1)*(t*t+1)

/-- A lower bound at every sufficiently large interval size. -/
theorem partitions_lower {n t k : ℕ} (ht : 2 ≤ t) (hn : cost t * k + t ≤ n) :
    k^k ≤ (partitions n t).card := by
  have hsize : (t+1)*((2*t+1)*((t*t+1)*k)) = cost t * k := by unfold cost; ring
  exact (packing_lower t k ht).trans (partitions_pad (by omega) (hsize ▸ hn))

/-- For fixed minimum length the logarithm of the count has order n log n.
The integer-power formulation also gives an explicit threshold and constants. -/
theorem growth_window (t n : ℕ) (ht : 2 ≤ t) (hn : (4*cost t)^2 ≤ n) :
    n^(n/(4*cost t)) ≤ (partitions n t).card ∧ (partitions n t).card ≤ n^n := by
  let C := cost t
  let j := n / (4*C)
  have hC : 0 < C := by dsimp [C,cost]; positivity
  have htC : t ≤ C := by dsimp [C,cost]; nlinarith [Nat.zero_le (t*t*t*t)]
  have denom : 0 < 4*C := by omega
  have hj : 4*C ≤ j := (Nat.le_div_iff_mul_le denom).mpr (by simpa [pow_two,C] using hn)
  have hjpos : 0 < j := by omega
  have hfit : C*(2*j)+t ≤ n := by
    have hi : (4*C)*j ≤ n := Nat.mul_div_le ..
    have hmul := Nat.mul_le_mul_left C (show 1 ≤ j by omega)
    nlinarith
  have hsize : n ≤ (2*j)^2 := by
    have hrem := Nat.mod_lt n denom
    have heq := Nat.div_add_mod n (4*C)
    change 4*C*j+n%(4*C)=n at heq
    have bound := Nat.mul_le_mul_right (j+1) hj
    nlinarith
  refine ⟨?_,partitions_upper (by omega)⟩
  calc
    n^j ≤ ((2*j)^2)^j := Nat.pow_le_pow_left hsize _
    _ = (2*j)^(2*j) := (pow_mul ..).symm
    _ ≤ _ := partitions_lower ht hfit

/-- On taking natural logarithms the count is of order n log n for each fixed t. -/
theorem log_growth {t : ℕ} (ht : 2 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (4*cost t)^2 ≤ n →
      c * (n:ℝ) * Real.log n ≤ Real.log ((partitions n t).card : ℝ) ∧
      Real.log ((partitions n t).card : ℝ) ≤ (n:ℝ)*Real.log n := by
  let D := 4*cost t
  have hD : 0 < D := by dsimp [D,cost]; positivity
  refine ⟨1 / (2*(D:ℝ)), by positivity, ?_⟩
  intro n hn
  let j := n / D
  have hj : D ≤ j := (Nat.le_div_iff_mul_le hD).mpr (by simpa [D,pow_two] using hn)
  have hj1 : 1 ≤ j := by omega
  have hn1 : 1 ≤ n := (Nat.one_le_pow 2 D hD).trans hn
  have hcast : (0:ℝ) < n := by exact_mod_cast hn1
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn1)
  have hNj : n ≤ 2*D*j := by
    have hmod := Nat.mod_lt n hD
    have heq := Nat.div_add_mod n D
    change D*j+n%D=n at heq
    have hprod := Nat.mul_le_mul_left D hj1
    nlinarith
  have jbound : 1 / (2*(D:ℝ)) * n ≤ (j:ℝ) := by
    have castbound : (n:ℝ) ≤ 2*(D:ℝ)*j := by exact_mod_cast hNj
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨hlo,hhi⟩ := growth_window t n ht hn
  have lo : (n:ℝ)^j ≤ ((partitions n t).card:ℝ) := by exact_mod_cast hlo
  have hi : ((partitions n t).card:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast hhi
  have la := Real.log_le_log (pow_pos hcast j) lo
  have lb := Real.log_le_log ((pow_pos hcast j).trans_le lo) hi
  rw [Real.log_pow] at la lb
  exact ⟨(mul_le_mul_of_nonneg_right jbound hlog).trans la,lb⟩

private theorem chunk_below {s t : ℕ} {P : Finset (Finset ℕ)} (h : Valid s t P)
    {b x} (hb : b ∈ P) (hx : x ∈ b) : x < s := by
  apply mem_range.mp
  rw [← h.2.1]
  exact mem_biUnion.mpr ⟨b, hb, hx⟩

private theorem chunk_append {s n t : ℕ} {P : Finset (Finset ℕ)} (h : Valid s t P)
    (hn : s + t ≤ n) : Valid n t (insert (Ico s n) P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_insert]
    apply h.1.insert
    intro b hb _
    apply disjoint_left.mpr
    intro x hx hxb
    exact (not_lt_of_ge (mem_Ico.mp hx).1) (chunk_below h hb hxb)
  · rw [biUnion_insert, h.2.1]
    ext x
    simp only [id_eq, mem_union, mem_Ico, mem_range]
    omega
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · refine ⟨s, 1, n-s, by decide, by omega, ?_⟩
      ext x
      simp only [mem_Ico, ap, mem_image, mem_range, Nat.mul_one]
      constructor
      · intro hx
        exact ⟨x-s, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    · exact h.2.2 b hb

private theorem chunk_cancel {s n t : ℕ} {P Q : Finset (Finset ℕ)} (hP : Valid s t P)
    (hQ : Valid s t Q) (hs : s < n) (heq : insert (Ico s n) P = insert (Ico s n) Q) :
    P = Q := by
  have fresh {R : Finset (Finset ℕ)} (h : Valid s t R) : Ico s n ∉ R :=
    fun hb => (lt_irrefl s) (chunk_below h hb (left_mem_Ico.mpr hs))
  simpa only [erase_insert (fresh hP), erase_insert (fresh hQ)] using
    congrArg (fun R : Finset (Finset ℕ) => R.erase (Ico s n)) heq

theorem chunk_step {s t : ℕ} (ht : 0 < t) :
    (partitions s t).card * (t+1) ≤ (partitions (s+3*t) t).card := by
  classical
  let split (p : Finset (Finset ℕ) × ℕ) :=
    insert (Ico (s+t+p.2) (s+3*t)) (insert (Ico s (s+t+p.2)) p.1)
  let options := partitions s t ×ˢ range (t+1)
  have maps {P : Finset (Finset ℕ)} {d : ℕ} (hP : Valid s t P) (hd : d ≤ t) :
      Valid (s+3*t) t (split (P,d)) :=
    chunk_append (chunk_append hP (by dsimp; omega)) (by dsimp; omega)
  have hinj : Set.InjOn split options := by
    rintro ⟨P,d⟩ hPd ⟨Q,e⟩ hQe heq
    obtain ⟨hP, hd⟩ := mem_product.mp hPd
    obtain ⟨hQ, he⟩ := mem_product.mp hQe
    have hp := mem_partitions.mp hP
    have hq := mem_partitions.mp hQ
    have hd' := mem_range.mp hd
    have he' := mem_range.mp he
    have hfirst : Ico s (s+t+d) = Ico s (s+t+e) := by
      have hleft : Ico s (s+t+d) ∈ split (P,d) := by simp [split]
      rw [heq] at hleft
      have hright : Ico s (s+t+e) ∈ split (Q,e) := by simp [split]
      by_contra hne
      have hdis := (maps hq (by omega : e ≤ t)).1 hleft hright hne
      exact disjoint_left.mp hdis (left_mem_Ico.mpr (by omega))
        (left_mem_Ico.mpr (by omega))
    have hde : d = e := by
      have hh := congrArg Finset.card hfirst
      simp only [Nat.card_Ico] at hh
      omega
    subst e
    refine Prod.ext ?_ rfl
    exact chunk_cancel hp hq (by omega : s < s+t+d)
      (chunk_cancel (chunk_append hp (by omega : s+t ≤ s+t+d))
        (chunk_append hq (by omega : s+t ≤ s+t+d)) (by omega : s+t+d < s+3*t) heq)
  have hcard : options.card ≤ (partitions (s+3*t) t).card := by
    apply card_le_card_of_injOn split _ hinj
    rintro ⟨P,d⟩ h
    obtain ⟨hP, hd⟩ := mem_product.mp h
    apply mem_partitions.mpr
    exact maps (mem_partitions.mp hP) (Nat.le_of_lt_succ (mem_range.mp hd))
  simpa only [options, card_product, card_range] using hcard

theorem chunk_lower {t : ℕ} (ht : 0 < t) (k : ℕ) :
    (t+1)^k ≤ (partitions (3*t*k) t).card := by
  induction k with
  | zero =>
    have hv : Valid 0 t ∅ := by simp [Valid]
    have hc : 0 < (partitions 0 t).card := card_pos.mpr ⟨∅, mem_partitions.mpr hv⟩
    rw [pow_zero, Nat.mul_zero]
    omega
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right (t+1) ih).trans (chunk_step ht)

private theorem uniform_geometric_bound (a r : ℕ) :
    (∑ j ∈ range (r + 1), a ^ j) ≤ (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ', pow_succ (a + 1)]
    simp only [pow_succ a, ← sum_mul, pow_zero]
    have h : 0 < (a + 1) ^ r := by positivity
    nlinarith [Nat.mul_le_mul_right a ih]

theorem partitions_uniform_upper {n t : ℕ} (ht : 2 ≤ t) :
    (partitions n t).card ≤ ((n + 1) ^ 3 + 1) ^ (n / t) := by
  classical
  let Triple := Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
  let block (c : Triple) := ap c.1.val c.2.1.val c.2.2.val
  let alphabet := univ.image block
  have size : alphabet.card ≤ (n + 1) ^ 3 := by
    calc
      alphabet.card ≤ (univ : Finset Triple).card := card_image_le
      _ = (n + 1) ^ 3 := by simp [Triple]; ring
  have bounded {P : Finset (Finset ℕ)} (hP : Valid n t P) {b : Finset ℕ} (hb : b ∈ P) :
      b ∈ alphabet ∧ t ≤ b.card := by
    have hsub : b ⊆ range n := by
      intro x hx
      rw [← hP.2.1]
      exact mem_biUnion.mpr ⟨b, hb, hx⟩
    obtain ⟨a, d, l, hd, hl, rfl⟩ := hP.2.2 b hb
    have hcard : (ap a d l).card = l := by
      unfold ap
      rw [card_image_of_injective _ (fun _ _ h =>
        Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)), card_range]
    have hlen := card_le_card hsub
    rw [hcard, card_range] at hlen
    have had : a + d ∈ ap a d l :=
      mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
    have hadd := mem_range.mp (hsub had)
    refine ⟨mem_image.mpr ⟨(⟨a, by omega⟩, ⟨d, by omega⟩, ⟨l, by omega⟩), mem_univ _, rfl⟩, ?_⟩
    simpa [hcard] using hl
  have hsubsets : partitions n t ⊆ (range (n / t + 1)).biUnion (fun j => alphabet.powersetCard j) := by
    intro P hP
    have hv := mem_partitions.mp hP
    have hsize : P.card ≤ n / t := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr
      calc
        P.card * t = ∑ _b ∈ P, t := by simp
        _ ≤ ∑ b ∈ P, b.card := sum_le_sum (fun b hb => (bounded hv hb).2)
        _ = (P.biUnion id).card := (card_biUnion hv.1).symm
        _ = n := by rw [hv.2.1, card_range]
    exact mem_biUnion.mpr ⟨P.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨fun b hb => (bounded hv hb).1, rfl⟩⟩
  calc
    (partitions n t).card ≤ _ := card_le_card hsubsets
    _ ≤ ∑ j ∈ range (n / t + 1), (alphabet.powersetCard j).card := card_biUnion_le
    _ ≤ ∑ j ∈ range (n / t + 1), ((n + 1) ^ 3) ^ j := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left size j)
    _ ≤ ((n + 1) ^ 3 + 1) ^ (n / t) := uniform_geometric_bound _ _

/-- Bounds valid for growing t as well as fixed t. -/
theorem variable_length_bounds {n t : ℕ} (ht : 2 ≤ t) (hn : t ≤ n) :
    (t+1)^((n-t)/(3*t)) ≤ (partitions n t).card ∧
    (partitions n t).card ≤ ((n+1)^3+1)^(n/t) := by
  refine ⟨?_, partitions_uniform_upper ht⟩
  have hsize := Nat.mul_div_le (n-t) (3*t)
  exact (chunk_lower (by omega : 0 < t) ((n-t)/(3*t))).trans
    (partitions_pad (by omega) (by omega))

/-- Unordered exact covers using only members of a prescribed block family. -/
noncomputable def covers (A : Finset (Finset ℕ)) (s : Finset ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact A.powerset.filter fun P => (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = s

private theorem mem_covers {A : Finset (Finset ℕ)} {s : Finset ℕ} {P : Finset (Finset ℕ)} :
    P ∈ covers A s ↔ P ⊆ A ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = s := by
  simp [covers]

/-- Each cover chooses exactly one block through the designated point. -/
theorem covers_rec (A : Finset (Finset ℕ)) (s : Finset ℕ) {x : ℕ} (hx : x ∈ s) :
    (covers A s).card = ∑ b ∈ A.filter (fun b => x ∈ b ∧ b ⊆ s), (covers A (s \ b)).card := by
  classical
  let B := A.filter (fun b => x ∈ b ∧ b ⊆ s)
  let R (b : Finset ℕ) := (covers A (s \ b)).image (insert b)
  have bin {b} (hb : b ∈ B) : b ∈ A ∧ x ∈ b ∧ b ⊆ s := mem_filter.mp hb
  have below {b P} (hP : P ∈ covers A (s \ b)) {c} (hc : c ∈ P) : c ⊆ s \ b := by
    rw [← (mem_covers.mp hP).2.2]
    exact fun z hz => mem_biUnion.mpr ⟨c,hc,hz⟩
  have fresh {b P} (hb : b ∈ B) (hP : P ∈ covers A (s \ b)) : b ∉ P := by
    intro hc
    exact (mem_sdiff.mp (below hP hc (bin hb).2.1)).2 (bin hb).2.1
  have split : covers A s = B.biUnion R := by
    ext P
    constructor
    · intro hP
      obtain ⟨hs,hd,he⟩ := mem_covers.mp hP
      obtain ⟨b,hb,hx'⟩ := mem_biUnion.mp (he ▸ hx)
      have bs : b ⊆ s := fun z hz => he ▸ mem_biUnion.mpr ⟨b,hb,hz⟩
      refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hs hb,hx',bs⟩,
        mem_image.mpr ⟨P.erase b,mem_covers.mpr ⟨(erase_subset ..).trans hs,hd.subset (erase_subset ..),?_⟩,
          insert_erase hb⟩⟩
      ext z
      constructor
      · intro hz
        obtain ⟨c,hc,hzc⟩ := mem_biUnion.mp hz
        obtain ⟨hcb,hc⟩ := mem_erase.mp hc
        exact mem_sdiff.mpr ⟨he ▸ mem_biUnion.mpr ⟨c,hc,hzc⟩,disjoint_left.mp (hd hc hb hcb) hzc⟩
      · intro hz
        obtain ⟨hze,hzb⟩ := mem_sdiff.mp hz
        obtain ⟨c,hc,hzc⟩ := mem_biUnion.mp (he ▸ hze)
        exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨fun h => hzb (h ▸ hzc),hc⟩,hzc⟩
    · intro hP
      obtain ⟨b,hb,hm⟩ := mem_biUnion.mp hP
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hm
      obtain ⟨hs,hd,he⟩ := mem_covers.mp hQ
      refine mem_covers.mpr ⟨insert_subset (bin hb).1 hs, ?_, ?_⟩
      · rw [coe_insert,Set.pairwiseDisjoint_insert]
        exact ⟨hd,fun c hc _ => disjoint_left.mpr (fun _ hz hzc => (mem_sdiff.mp (below hQ hc hzc)).2 hz)⟩
      · rw [biUnion_insert,he]
        change b ∪ (s \ b) = s
        ext z
        simp only [mem_union,mem_sdiff]
        by_cases hz : z ∈ b
        · simp [hz,(bin hb).2.2 hz]
        · simp [hz]
  have uniqueR : (B : Set (Finset ℕ)).PairwiseDisjoint R := by
    intro b hb c hc hbc
    apply disjoint_left.mpr
    intro P hPb hPc
    obtain ⟨Q,hQ,hEQ⟩ := mem_image.mp hPb
    obtain ⟨U,hU,hEU⟩ := mem_image.mp hPc
    have hcP : c ∈ P := hEU ▸ mem_insert_self ..
    rw [← hEQ] at hcP
    have hcQ := (mem_insert.mp hcP).resolve_left (Ne.symm hbc)
    exact (mem_sdiff.mp (below hQ hcQ (bin hc).2.1)).2 (bin hb).2.1
  rw [split,card_biUnion uniqueR]
  apply sum_congr rfl
  intro b hb
  apply card_image_of_injOn
  intro Q hQ U hU he
  have eq := congrArg (fun P : Finset (Finset ℕ) => P.erase b) he
  simpa only [erase_insert (fresh hb hQ),erase_insert (fresh hb hU)] using eq

noncomputable def allowed (n t : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range n).powerset.filter (IsBlock t)

theorem partitions_eq_covers (n t : ℕ) : partitions n t = covers (allowed n t) (range n) := by
  classical
  ext P
  rw [mem_partitions, mem_covers]
  constructor
  · rintro ⟨hd,he,hb⟩
    refine ⟨?_,hd,he⟩
    intro b h
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun x hx => he ▸ mem_biUnion.mpr ⟨b,h,hx⟩),hb b h⟩
  · rintro ⟨h,hd,he⟩
    exact ⟨hd,he,fun b hb => (mem_filter.mp (h hb)).2⟩

theorem ap_recurrence {n t : ℕ} (hn : 0 < n) :
    (partitions n t).card =
    ∑ b ∈ (allowed n t).filter (fun b => 0 ∈ b ∧ b ⊆ range n),
      (covers (allowed n t) (range n \ b)).card := by
  rw [partitions_eq_covers]
  exact covers_rec _ _ (mem_range.mpr hn)

#print axioms packing_lower
#print axioms partitions_lower
#print axioms partitions_upper
#print axioms growth_window
#print axioms log_growth
#print axioms chunk_lower
#print axioms partitions_uniform_upper
#print axioms variable_length_bounds
#print axioms covers_rec
#print axioms ap_recurrence
end APPacking
