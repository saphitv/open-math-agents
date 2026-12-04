import OMAReductions.R_oeis_a127441_R1
import Mathlib.Tactic.NormNum.Prime

/-!
For A127441, a single prime can certify an entire interval of starting
integers. Also, after the base case 117, it suffices to check starting
integers that are prime.
-/
namespace OMA.A127441

/-- The same prime witnesses every starting point between a and that prime. -/
theorem witness_of_interval {a n p : ℕ} (hp : p.Prime) (ha : a ≤ n) (hn : n < p)
    (hg : (p - a)^2 ≤ a) : ∃ q : ℕ, q.Prime ∧ n < q ∧ (q - n)^2 ≤ n := by
  refine ⟨p, hp, hn, ?_⟩
  have hsub : p - n ≤ p - a := by omega
  exact (Nat.pow_le_pow_left hsub 2).trans (hg.trans ha)

/-- The full problem is equivalent to its restriction to prime starting points.
For composite n > 117, a witness at n-1 still works at n. -/
theorem iff_prime_starts : OMA.R_oeis_a127441_R1.H2 ↔
    ∀ n : ℕ, 116 < n → n.Prime →
      ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n)^2 ≤ n := by
  constructor
  · exact fun h n hn _ => h n hn
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases he : n = 117
      · subst n
        exact ⟨127, by norm_num, by decide, by decide⟩
      by_cases hp : n.Prime
      · exact h n hn hp
      · obtain ⟨p, hpr, hlt, hg⟩ := ih (n-1) (by omega) (by omega)
        have hne : p ≠ n := fun eq => hp (eq ▸ hpr)
        exact witness_of_interval hpr (by omega) (by omega) hg

/-- Each element is a prime within square-root distance of the previous start.
The first start need not itself be prime. -/
private def ChainOK (start : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ start < p ∧ (p - start)^2 ≤ start ∧ ChainOK p ps

/-- A checked chain covers all starts from its initial start through the
integer immediately preceding its last prime. -/
private theorem chain_covers (ps : List ℕ) : ∀ a n : ℕ, ChainOK a ps →
    a ≤ n → n < ps.foldl (fun _ p => p) a →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n)^2 ≤ n := by
  induction ps with
  | nil =>
    intro a n _ ha hn
    simp only [List.foldl_nil] at hn
    omega
  | cons p ps ih =>
    intro a n h ha hn
    change p.Prime ∧ a < p ∧ (p-a)^2 ≤ a ∧ ChainOK p ps at h
    by_cases hlt : n < p
    · exact witness_of_interval h.1 ha hlt h.2.2.1
    · exact ih p n h.2.2.2 (by omega) (by simpa only [List.foldl_cons] using hn)


private def block0 : List ℕ :=
  [127, 137, 139, 149, 157, 167, 179, 191, 199, 211,
   223, 233, 241, 251, 263, 277, 293, 307, 317, 331,
   349, 367, 383, 401, 421, 439, 457, 467, 487, 509,
   523, 541, 563, 577, 601, 619, 643, 661, 683, 709,
   733, 757, 773, 797, 823, 839]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block0_ok : ChainOK 117 block0 := by
  norm_num [block0, ChainOK]

private def block1 : List ℕ :=
  [863, 887, 911, 941, 971, 997, 1021, 1051, 1069, 1097,
   1129, 1153, 1181, 1213, 1237, 1259, 1291, 1321, 1327, 1361,
   1381, 1409, 1439, 1471, 1499, 1531, 1567, 1601, 1637, 1669,
   1709, 1747, 1787, 1823, 1861, 1901, 1933, 1973, 2017, 2053,
   2089, 2131, 2161, 2207, 2251, 2297]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block1_ok : ChainOK 839 block1 := by
  norm_num [block1, ChainOK]

private def block2 : List ℕ :=
  [2341, 2389, 2437, 2477, 2521, 2557, 2593, 2633, 2683, 2731,
   2777, 2819, 2861, 2909, 2957, 3011, 3061, 3109, 3163, 3217,
   3271, 3323, 3373, 3413, 3469, 3527, 3583, 3637, 3697, 3739,
   3797, 3853, 3911, 3967, 4027, 4079, 4139, 4201, 4261, 4297,
   4357, 4423, 4483, 4549, 4603, 4663]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block2_ok : ChainOK 2297 block2 := by
  norm_num [block2, ChainOK]

private def block3 : List ℕ :=
  [4729, 4793, 4861, 4919, 4987, 5051, 5119, 5189, 5261, 5333,
   5399, 5471, 5531, 5591, 5659, 5717, 5791, 5867, 5939, 6011,
   6079, 6151, 6229, 6301, 6379, 6451, 6529, 6607, 6679, 6737,
   6803, 6883, 6961, 7043, 7121, 7193, 7253, 7333, 7417, 7499,
   7583, 7669, 7753, 7841, 7927, 8011]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block3_ok : ChainOK 4663 block3 := by
  norm_num [block3, ChainOK]

private def block4 : List ℕ :=
  [8093, 8179, 8269, 8353, 8443, 8527, 8609, 8699, 8783, 8867,
   8951, 9043, 9137, 9227, 9323, 9419, 9511, 9601, 9697, 9791,
   9887, 9973, 10069, 10169, 10267, 10357, 10457, 10559, 10657, 10753,
   10853, 10957, 11059, 11161, 11261, 11353, 11447, 11551, 11657, 11743,
   11839, 11941, 12049, 12157, 12263, 12373]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block4_ok : ChainOK 8011 block4 := by
  norm_num [block4, ChainOK]

private def block5 : List ℕ :=
  [12479, 12589, 12697, 12809, 12919, 13009, 13121, 13229, 13339, 13451,
   13553, 13669, 13781, 13883, 13999, 14107, 14221, 14327, 14437, 14557,
   14669, 14783, 14897, 15017, 15139, 15259, 15377, 15497, 15619, 15739,
   15859, 15973, 16097, 16223, 16349, 16453, 16573, 16699, 16823, 16943,
   17053, 17183, 17299, 17419, 17539, 17669]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block5_ok : ChainOK 12373 block5 := by
  norm_num [block5, ChainOK]

private def block6 : List ℕ :=
  [17791, 17923, 18049, 18181, 18313, 18443, 18553, 18679, 18803, 18919,
   19051, 19183, 19319, 19457, 19583, 19717, 19853, 19993, 20129, 20269,
   20411, 20551, 20693, 20809, 20947, 21089, 21227, 21347, 21493, 21617,
   21757, 21893, 22039, 22171, 22307, 22453, 22573, 22721, 22871, 23021,
   23167, 23311, 23459, 23609, 23761, 23911]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block6_ok : ChainOK 17669 block6 := by
  norm_num [block6, ChainOK]

private def block7 : List ℕ :=
  [24061, 24203, 24337, 24481, 24631, 24781, 24923, 25073, 25229, 25373,
   25523, 25679, 25819, 25969, 26119, 26267, 26423, 26573, 26731, 26893,
   27043, 27197, 27361, 27509, 27673, 27827, 27983, 28123, 28289, 28447,
   28607, 28771, 28933, 29101, 29269, 29437, 29599, 29761, 29927, 30097,
   30269, 30431, 30593, 30763, 30937, 31091]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block7_ok : ChainOK 23911 block7 := by
  norm_num [block7, ChainOK]

private def block8 : List ℕ :=
  [31267, 31397, 31573, 31741, 31907, 32083, 32261, 32429, 32609, 32789,
   32969, 33149, 33331, 33503, 33679, 33857, 34039, 34217, 34381, 34549,
   34729, 34913, 35099, 35281, 35461, 35617, 35803, 35983, 36161, 36343,
   36529, 36713, 36901, 37087, 37277, 37463, 37649, 37831, 38011, 38201,
   38393, 38569, 38749, 38933, 39119, 39313]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block8_ok : ChainOK 31091 block8 := by
  norm_num [block8, ChainOK]

private def block9 : List ℕ :=
  [39511, 39709, 39901, 40099, 40289, 40487, 40639, 40829, 41023, 41221,
   41413, 41611, 41813, 42017, 42221, 42409, 42611, 42797, 43003, 43207,
   43411, 43613, 43801, 43997, 44203, 44389, 44587, 44797, 45007, 45197,
   45403, 45613, 45823, 46027, 46237, 46451, 46663, 46877, 47093, 47309,
   47521, 47737, 47951, 48163, 48371, 48589]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block9_ok : ChainOK 39313 block9 := by
  norm_num [block9, ChainOK]

private def block10 : List ℕ :=
  [48809, 49019, 49223, 49433, 49639, 49853, 50069, 50291, 50513, 50723,
   50929, 51151, 51361, 51581, 51803, 52027, 52253, 52457, 52673, 52901,
   53129, 53359, 53569, 53791, 54013, 54217, 54449, 54679, 54907, 55127,
   55351, 55579, 55813, 56041, 56269, 56503, 56737, 56963, 57193, 57427,
   57653, 57881, 58111, 58337, 58573, 58789]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block10_ok : ChainOK 48589 block10 := by
  norm_num [block10, ChainOK]

private def block11 : List ℕ :=
  [59029, 59263, 59497, 59729, 59971, 60209, 60449, 60689, 60923, 61169,
   61409, 61651, 61879, 62119, 62351, 62597, 62827, 63073, 63317, 63559,
   63809, 64037, 64283, 64513, 64763, 65011, 65257, 65497, 65731, 65983,
   66239, 66491, 66739, 66977, 67231, 67489, 67741, 67993, 68239, 68491,
   68749, 69011, 69263, 69499, 69761, 70019]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block11_ok : ChainOK 58789 block11 := by
  norm_num [block11, ChainOK]

private def block12 : List ℕ :=
  [70271, 70529, 70793, 71059, 71317, 71569, 71821, 72077, 72341, 72577,
   72823, 73091, 73361, 73613, 73883, 74149, 74419, 74687, 74959, 75227,
   75479, 75743, 76003, 76261, 76537, 76801, 77069, 77339, 77617, 77893,
   78167, 78439, 78713, 78989, 79259, 79537, 79817, 80077, 80347, 80629,
   80911, 81181, 81463, 81737, 82021, 82307]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block12_ok : ChainOK 70019 block12 := by
  norm_num [block12, ChainOK]

private def block13 : List ℕ :=
  [82591, 82847, 83117, 83401, 83689, 83969, 84247, 84533, 84811, 85093,
   85381, 85669, 85933, 86209, 86501, 86783, 87071, 87359, 87649, 87943,
   88237, 88523, 88819, 89113, 89399, 89689, 89983, 90281, 90547, 90847,
   91141, 91433, 91733, 92033, 92333, 92627, 92927, 93229, 93529, 93827,
   94121, 94427, 94727, 95027, 95327, 95633]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block13_ok : ChainOK 82307 block13 := by
  norm_num [block13, ChainOK]

private def block14 : List ℕ :=
  [95929, 96233, 96527, 96827, 97127, 97429, 97729, 98041, 98347, 98641,
   98953, 99259, 99571, 99881, 100193]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block14_ok : ChainOK 95633 block14 := by
  norm_num [block14, ChainOK]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The prime interval claim holds for every integer from 117 through 100000. -/
theorem verified_through_100000 (n : ℕ) (hn : 116 < n) (hb : n ≤ 100000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p-n)^2 ≤ n := by
  by_cases h0 : n < 839
  · apply chain_covers block0 117 n block0_ok (by omega)
    change n < 839
    exact h0
  by_cases h1 : n < 2297
  · apply chain_covers block1 839 n block1_ok (by omega)
    change n < 2297
    exact h1
  by_cases h2 : n < 4663
  · apply chain_covers block2 2297 n block2_ok (by omega)
    change n < 4663
    exact h2
  by_cases h3 : n < 8011
  · apply chain_covers block3 4663 n block3_ok (by omega)
    change n < 8011
    exact h3
  by_cases h4 : n < 12373
  · apply chain_covers block4 8011 n block4_ok (by omega)
    change n < 12373
    exact h4
  by_cases h5 : n < 17669
  · apply chain_covers block5 12373 n block5_ok (by omega)
    change n < 17669
    exact h5
  by_cases h6 : n < 23911
  · apply chain_covers block6 17669 n block6_ok (by omega)
    change n < 23911
    exact h6
  by_cases h7 : n < 31091
  · apply chain_covers block7 23911 n block7_ok (by omega)
    change n < 31091
    exact h7
  by_cases h8 : n < 39313
  · apply chain_covers block8 31091 n block8_ok (by omega)
    change n < 39313
    exact h8
  by_cases h9 : n < 48589
  · apply chain_covers block9 39313 n block9_ok (by omega)
    change n < 48589
    exact h9
  by_cases h10 : n < 58789
  · apply chain_covers block10 48589 n block10_ok (by omega)
    change n < 58789
    exact h10
  by_cases h11 : n < 70019
  · apply chain_covers block11 58789 n block11_ok (by omega)
    change n < 70019
    exact h11
  by_cases h12 : n < 82307
  · apply chain_covers block12 70019 n block12_ok (by omega)
    change n < 82307
    exact h12
  by_cases h13 : n < 95633
  · apply chain_covers block13 82307 n block13_ok (by omega)
    change n < 95633
    exact h13
  apply chain_covers block14 95633 n block14_ok (by omega)
  change n < 100193
  omega

end OMA.A127441

#print axioms OMA.A127441.iff_prime_starts
#print axioms OMA.A127441.verified_through_100000
