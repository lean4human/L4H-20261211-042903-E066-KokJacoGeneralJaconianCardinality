import Target

private noncomputable def Jaco.alpha (a : ℕ) : ℝ :=
  (Real.sqrt ((a : ℝ) ^ 2 + 4) - a) / 2

private noncomputable def Jaco.beta (a : ℕ) : ℝ := 1 / (1 + alpha a)

private noncomputable def Jaco.first (a i : ℕ) : ℕ :=
  ⌊(i : ℝ) * alpha a + beta a⌋₊

private noncomputable def Jaco.endpoint (a i : ℕ) : ℕ := a * i + first a i

private theorem Jaco.alpha_pos (a : ℕ) : 0 < alpha a := by
  have hs := Real.sq_sqrt (show 0 ≤ (a : ℝ) ^ 2 + 4 by positivity)
  have hn := Real.sqrt_nonneg ((a : ℝ) ^ 2 + 4)
  unfold alpha
  nlinarith

private theorem Jaco.alpha_lt_one {a : ℕ} (ha : 0 < a) : alpha a < 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ (a : ℝ) ^ 2 + 4 by positivity)
  have hn := Real.sqrt_nonneg ((a : ℝ) ^ 2 + 4)
  have hap : 0 < (a : ℝ) := by exact_mod_cast ha
  unfold alpha
  nlinarith

private theorem Jaco.alpha_eq (a : ℕ) : alpha a * ((a : ℝ) + alpha a) = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ (a : ℝ) ^ 2 + 4 by positivity)
  unfold alpha
  nlinarith

private theorem Jaco.beta_pos (a : ℕ) : 0 < beta a := by
  have := alpha_pos a
  unfold beta
  positivity

private theorem Jaco.beta_eq (a : ℕ) : beta a * (1 + alpha a) = 1 := by
  have := alpha_pos a
  unfold beta
  field_simp

private theorem Jaco.alpha_irrational {a : ℕ} (ha : 0 < a) : Irrational (alpha a) := by
  have h : ¬ IsSquare (a ^ 2 + 4) := by
    rcases Nat.eq_or_lt_of_le (show 1 ≤ a by omega) with h | h
    · subst a
      exact Nat.prime_five.not_isSquare
    · rintro ⟨k, hk⟩
      by_cases hka : k ≤ a
      · have := Nat.mul_le_mul hka hka
        nlinarith
      · have h : a + 1 ≤ k := by omega
        have := Nat.mul_le_mul h h
        nlinarith
  have hr := irrational_sqrt_natCast_iff.mpr h
  have hi : Irrational (Real.sqrt ((a : ℝ) ^ 2 + 4)) := by
    exact_mod_cast hr
  simpa [alpha] using (hi.sub_natCast a).div_ratCast (q := 2) (by norm_num)

private theorem Jaco.coordinate_irrational {a : ℕ} (ha : 0 < a) (i : ℕ) :
    Irrational ((i : ℝ) * alpha a + beta a) := by
  have hap : 0 < (a : ℝ) := by exact_mod_cast ha
  have he : beta a = ((a : ℝ) - 1 + alpha a) / a := by
    apply (eq_div_iff hap.ne').mpr
    have hprod : ((a : ℝ) - 1 + alpha a) * (1 + alpha a) = a := by
      nlinarith [alpha_eq a]
    have := beta_eq a
    apply mul_right_cancel₀ (show 1 + alpha a ≠ 0 by have := alpha_pos a; positivity)
    linear_combination (a : ℝ) * this - hprod
  let p : ℚ := i + 1 / a
  let q : ℚ := ((a : ℚ) - 1) / a
  have hp : p ≠ 0 := by
    have : 0 < (a : ℚ) := by exact_mod_cast ha
    exact ne_of_gt (by unfold p; positivity)
  have h := ((alpha_irrational ha).ratCast_mul hp).add_ratCast q
  convert h using 1
  push_cast [p, q]
  rw [he]
  ring

private theorem Jaco.first_mono (a : ℕ) : Monotone (first a) := by
  intro i j hij
  have hr : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact Nat.floor_mono (by linarith [mul_le_mul_of_nonneg_right hr (alpha_pos a).le])

private theorem Jaco.adjoint {a : ℕ} (ha : 0 < a) (i j : ℕ) :
    first a i ≤ j ↔ i ≤ endpoint a j := by
  unfold endpoint first
  have hpos : 0 ≤ (i : ℝ) * alpha a + beta a := by
    have := alpha_pos a
    have := beta_pos a
    positivity
  have hjpos : 0 ≤ (j : ℝ) * alpha a + beta a := by
    have := alpha_pos a
    have := beta_pos a
    positivity
  rw [← Nat.lt_succ_iff, Nat.floor_lt hpos]
  rw [add_comm (a * j), ← Nat.floor_add_natCast hjpos, Nat.le_floor_iff (by positivity)]
  push_cast
  have halpha := alpha_pos a
  have hf : alpha a * ((j : ℝ) * alpha a + beta a + (a : ℝ) * j) =
      (j : ℝ) + 1 - beta a := by
    linear_combination (j : ℝ) * alpha_eq a + beta_eq a
  calc
    (i : ℝ) * alpha a + beta a < (j : ℝ) + 1 ↔
      (i : ℝ) * alpha a + beta a ≤ (j : ℝ) + 1 := by
        rw [lt_iff_le_and_ne]
        have hne := (coordinate_irrational ha i).ne_nat (j + 1)
        push_cast at hne
        simp [hne]
    _ ↔ (i : ℝ) * alpha a ≤ (j : ℝ) + 1 - beta a := by constructor <;> intro hh <;> linarith
    _ ↔ (i : ℝ) ≤ (j : ℝ) * alpha a + beta a + (a : ℝ) * j := by
      rw [← hf, mul_comm (i : ℝ) (alpha a), mul_le_mul_iff_right₀ halpha]

private theorem Jaco.first_pos {a i : ℕ} (ha : 0 < a) (hi : 0 < i) : 0 < first a i := by
  have hb : beta a < 1 := by
    have h := alpha_pos a
    unfold beta
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hzero : first a 0 = 0 := by
    unfold first
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hlt := (Nat.floor_lt_one (beta_pos a).le).mpr hb
    omega
  have h := adjoint ha i 0
  unfold endpoint at h
  omega

private theorem Jaco.first_le {a i : ℕ} (ha : 0 < a) : first a i ≤ i := by
  apply (adjoint ha i i).mpr
  unfold endpoint
  have := Nat.le_mul_of_pos_left i ha
  omega

private theorem Jaco.first_succ {a : ℕ} (ha : 0 < a) (i : ℕ) :
    first a (i + 1) ≤ first a i + 1 := by
  unfold first
  have hz : 0 ≤ (i : ℝ) * alpha a + beta a := by
    have := alpha_pos a
    have := beta_pos a
    positivity
  rw [← Nat.floor_add_one hz]
  apply Nat.floor_mono
  push_cast
  nlinarith [alpha_lt_one ha]

private def Jaco.table (a n : ℕ) : Array ℕ :=
  Nat.rec (motive := fun _ => Array ℕ) (List.toArray [0])
    (fun m table =>
      let i := m + 1
      let indegree := ((Finset.Ico 1 i).filter fun j => i ≤ table[j]!).card
      table.push ((a + 1) * i - indegree)) n

private theorem Jaco.table_size (a n : ℕ) : (table a n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((table a n).push _).size = _
    rw [Array.size_push, ih]

private theorem Jaco.table_entry {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ∀ i, i ≤ n → (table a n)[i]! = endpoint a i := by
  induction n with
  | zero =>
    intro i hi
    have hi' : i = 0 := by omega
    subst i
    have hz : first a 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact first_le ha
    simp [table, endpoint, hz]
  | succ n ih =>
    intro i hi
    have hsize := table_size a n
    change ((table a n).push ((a + 1) * (n + 1) -
      ((Finset.Ico 1 (n + 1)).filter fun j => n + 1 ≤ (table a n)[j]!).card))[i]! = _
    by_cases h : i < n + 1
    · have his : i < (table a n).size := by omega
      rw [getElem!_pos _ _ (by simp [hsize]; omega), Array.getElem_push_lt (h := his)]
      simpa only [getElem!_pos (table a n) i his] using ih i (by omega)
    · have hi' : i = n + 1 := by omega
      subst i
      have hfilter : (Finset.Ico 1 (n + 1)).filter
          (fun j => n + 1 ≤ (table a n)[j]!) = Finset.Ico (first a (n + 1)) (n + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hj, hj'⟩, hval⟩
          rw [ih j (by omega)] at hval
          exact ⟨(adjoint ha _ _).mpr hval, hj'⟩
        · rintro ⟨hj, hj'⟩
          refine ⟨⟨(first_pos ha (show 0 < n + 1 by omega)).trans_le hj, hj'⟩, ?_⟩
          rw [ih j (by omega)]
          exact (adjoint ha _ _).mp hj
      rw [getElem!_pos _ _ (by simp [hsize]), Array.getElem_push]
      simp only [hsize, lt_self_iff_false, dite_false]
      rw [hfilter, Nat.card_Ico]
      have hirst : first a (n + 1) ≤ n + 1 := first_le ha
      unfold endpoint
      rw [Nat.add_mul]
      omega

private def Jaco.degree (a n i : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun j => j < i ∧ i ≤ (table a n)[j]!).card +
    ((Finset.Icc 1 n).filter fun j => i < j ∧ j ≤ (table a n)[i]!).card

private theorem Jaco.degree_eq {a n i : ℕ} (ha : 0 < a) (hi : i ∈ Finset.Icc 1 n) :
    degree a n i = min (a * i) (n - first a i) := by
  obtain ⟨hi₀, hin⟩ := Finset.mem_Icc.mp hi
  have h₁ : ((Finset.Icc 1 n).filter fun j => j < i ∧ i ≤ (table a n)[j]!) =
      Finset.Ico (first a i) i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨_, hjn⟩, hji, hval⟩
      rw [table_entry ha n j hjn] at hval
      exact ⟨(adjoint ha _ _).mpr hval, hji⟩
    · rintro ⟨hj, hji⟩
      have hjn : j ≤ n := hji.le.trans hin
      exact ⟨⟨(first_pos ha hi₀).trans_le hj, hjn⟩, hji,
        by rw [table_entry ha n j hjn]; exact (adjoint ha _ _).mp hj⟩
  have h₂ : ((Finset.Icc 1 n).filter fun j => i < j ∧ j ≤ (table a n)[i]!) =
      Finset.Icc (i + 1) (min n (endpoint a i)) := by
    ext j
    rw [table_entry ha n i hin]
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_min]
    omega
  rw [degree, h₁, h₂, Nat.card_Ico, Nat.card_Icc]
  have hc : first a i ≤ i := first_le ha
  have hep : i ≤ endpoint a i := (adjoint ha i i).mp hc
  have hh : i ≤ min n (endpoint a i) := le_min hin hep
  unfold endpoint at *
  omega

private theorem Jaco.maximum_at {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    (Finset.Icc 1 n).sup (degree a n) = n - first a (first a n) := by
  let r := first a n
  let q := first a r
  have hr : 0 < r := first_pos ha hn
  have hrn : r ≤ n := first_le ha
  have he : n ≤ endpoint a r := (adjoint ha _ _).mp le_rfl
  have hq : q ≤ n := (first_le ha).trans hrn
  have hrdeg : degree a n r = n - q := by
    rw [degree_eq ha (Finset.mem_Icc.mpr ⟨hr, hrn⟩)]
    apply min_eq_right
    unfold endpoint at he
    change n - q ≤ a * r
    change n ≤ a * r + q at he
    omega
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [degree_eq ha hi]
    by_cases hir : r ≤ i
    · have h := first_mono a hir
      exact (min_le_right _ _).trans (Nat.sub_le_sub_left h n)
    · have he' : endpoint a i < n := lt_of_not_ge (fun h => hir ((adjoint ha _ _).mpr h))
      have hai : i + 1 ≤ r := by omega
      have ha' : a * i ≤ a * (r - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hprev : endpoint a (r - 1) < n :=
        lt_of_not_ge (fun h => by
          have h' := (adjoint ha n (r - 1)).mpr h
          change r ≤ r - 1 at h'
          omega)
      have hr' : first a r ≤ first a (r - 1) + 1 := by
        have hs := first_succ ha (r - 1)
        simpa only [show r - 1 + 1 = r by omega] using hs
      unfold endpoint at hprev
      change min (a * i) (n - first a i) ≤ n - q
      apply (min_le_left _ _).trans
      change q ≤ first a (r - 1) + 1 at hr'
      omega
  · rw [← hrdeg]
    exact Finset.le_sup (f := degree a n) (Finset.mem_Icc.mpr ⟨hr, hrn⟩)

private theorem Jaco.ceil_iff {a : ℕ} (ha : 0 < a) (d i : ℕ) :
    (d + (a - 1)) / a ≤ i ↔ d ≤ a * i := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul, mul_comm i a]
  omega

private theorem Jaco.maximizers {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    ((Finset.Icc 1 n).filter fun i => degree a n i = (Finset.Icc 1 n).sup (degree a n)).card =
      min n (endpoint a (first a (first a n))) + 1 -
        max 1 ((n - first a (first a n) + (a - 1)) / a) := by
  rw [← Nat.card_Icc, maximum_at ha hn]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff, ceil_iff ha]
  constructor
  · rintro ⟨hi, hd⟩
    have hmem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr hi
    rw [degree_eq ha hmem] at hd
    have h₁ := min_le_left (a * i) (n - first a i)
    have h₂ := min_le_right (a * i) (n - first a i)
    rw [hd] at h₁ h₂
    have hq : first a (first a n) ≤ n := (first_le ha).trans (first_le ha)
    have hci : first a i ≤ n := (first_le ha).trans hi.2
    exact ⟨⟨hi.1, h₁⟩, hi.2, (adjoint ha _ _).mp (by omega)⟩
  · rintro ⟨⟨hi, hleft⟩, hin, hright⟩
    have hmem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi, hin⟩
    refine ⟨⟨hi, hin⟩, ?_⟩
    apply le_antisymm
    · have h := Finset.le_sup (f := degree a n) hmem
      rwa [maximum_at ha hn] at h
    · rw [degree_eq ha hmem]
      exact le_min hleft (Nat.sub_le_sub_left ((adjoint ha _ _).mpr hright) n)

theorem wishpool_solution : wishpool_target_prop := by
  intro a n ha hn
  dsimp only
  simp only [Int.floor_toNat]
  exact Jaco.maximizers ha hn
