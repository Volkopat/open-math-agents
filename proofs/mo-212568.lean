import OMAStatements.S_mo_212568

open OMA.S_mo_212568

def cmpl {n : ℕ} (A : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun i j => !A i j

lemma rowSum_le {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n) : rowSum A i ≤ n := by
  unfold rowSum
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma colSum_le {n : ℕ} (A : Fin n → Fin n → Bool) (j : Fin n) : colSum A j ≤ n := by
  unfold colSum
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma rowSum_cmpl {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n) :
    rowSum (cmpl A) i = n - rowSum A i := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => A i j = true)
  have h2 : (Finset.univ.filter (fun j => ¬ A i j = true)).card = rowSum (cmpl A) i := by
    unfold rowSum cmpl
    congr 1
    ext j
    simp
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold rowSum at *
  omega

lemma colSum_cmpl {n : ℕ} (A : Fin n → Fin n → Bool) (j : Fin n) :
    colSum (cmpl A) j = n - colSum A j := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => A i j = true)
  have h2 : (Finset.univ.filter (fun i => ¬ A i j = true)).card = colSum (cmpl A) j := by
    unfold colSum cmpl
    congr 1
    ext i
    simp
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold colSum at *
  omega

lemma cmpl_cmpl {n : ℕ} (A : Fin n → Fin n → Bool) : cmpl (cmpl A) = A := by
  funext i j
  simp [cmpl]

lemma total_le {n : ℕ} (A : Fin n → Fin n → Bool) : total A ≤ n * n := by
  unfold total
  calc _ ≤ ∑ _i : Fin n, n := Finset.sum_le_sum (fun i _ => rowSum_le A i)
    _ = n * n := by simp

lemma total_cmpl {n : ℕ} (A : Fin n → Fin n → Bool) : total (cmpl A) = n * n - total A := by
  have h1 : ∀ i, rowSum (cmpl A) i + rowSum A i = n := by
    intro i
    rw [rowSum_cmpl]
    have := rowSum_le A i
    omega
  have h2 : total (cmpl A) + total A = n * n := by
    unfold total
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ _i : Fin n, n := Finset.sum_congr rfl (fun i _ => h1 i)
      _ = n * n := by simp
  omega

lemma cmpl_mem {n : ℕ} (A : Fin n → Fin n → Bool) (hA : A ∈ T n) : cmpl A ∈ T n := by
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  intro i j h
  rw [rowSum_cmpl, colSum_cmpl] at h
  have := rowSum_le A i
  have := colSum_le A j
  exact hA i j (by omega)

lemma part1 (n : ℕ) (hn : Odd n) :
    ((T n).filter (fun A => Even (total A))).card
      = ((T n).filter (fun A => Odd (total A))).card := by
  have hnn : (n * n) % 2 = 1 := Nat.odd_iff.mp (hn.mul hn)
  generalize hm : n * n = m at hnn
  apply Finset.card_nbij' (fun A => cmpl A) (fun A => cmpl A)
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter] at hA ⊢
    refine ⟨cmpl_mem A hA.1, ?_⟩
    have h := total_le A
    have e := total_cmpl A
    rw [hm] at h e
    rw [Nat.odd_iff]
    have := Nat.even_iff.mp hA.2
    omega
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter] at hA ⊢
    refine ⟨cmpl_mem A hA.1, ?_⟩
    have h := total_le A
    have e := total_cmpl A
    rw [hm] at h e
    rw [Nat.even_iff]
    have := Nat.odd_iff.mp hA.2
    omega
  · intro A _
    exact cmpl_cmpl A
  · intro A _
    exact cmpl_cmpl A

lemma rowSum_eq {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n) :
    rowSum A i = ∑ j, (A i j).toNat := by
  unfold rowSum
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  cases A i j <;> rfl

lemma colSum_eq {n : ℕ} (A : Fin n → Fin n → Bool) (j : Fin n) :
    colSum A j = ∑ i, (A i j).toNat := by
  unfold colSum
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases A i j <;> rfl

def rp {k : ℕ} (B : Fin k → Fin k → Bool) (i : Fin k) : Bool :=
  decide ((∑ j, (B i j).toNat) % 2 = 1)

def cp {k : ℕ} (B : Fin k → Fin k → Bool) (j : Fin k) : Bool :=
  decide ((∑ i, (B i j).toNat) % 2 = 0)

def cor {k : ℕ} (B : Fin k → Fin k → Bool) : Bool :=
  decide ((∑ j, (cp B j).toNat) % 2 = 1)

lemma rp_toNat {k : ℕ} (B : Fin k → Fin k → Bool) (i : Fin k) :
    (rp B i).toNat = (∑ j, (B i j).toNat) % 2 := by
  unfold rp
  by_cases h : (∑ j, (B i j).toNat) % 2 = 1
  · simp [h]
  · simp [h]; omega

lemma cp_toNat {k : ℕ} (B : Fin k → Fin k → Bool) (j : Fin k) :
    (cp B j).toNat = (1 + ∑ i, (B i j).toNat) % 2 := by
  unfold cp
  by_cases h : (∑ i, (B i j).toNat) % 2 = 0
  · simp [h]; omega
  · simp [h]; omega

lemma cor_toNat {k : ℕ} (B : Fin k → Fin k → Bool) :
    (cor B).toNat = (∑ j, (cp B j).toNat) % 2 := by
  unfold cor
  by_cases h : (∑ j, (cp B j).toNat) % 2 = 1
  · simp [h]
  · simp [h]; omega

def ext {k : ℕ} (B : Fin k → Fin k → Bool) : Fin (k + 1) → Fin (k + 1) → Bool :=
  fun i j => Fin.lastCases (motive := fun _ => Bool)
    (Fin.lastCases (motive := fun _ => Bool) (cor B) (fun j' => cp B j') j)
    (fun i' => Fin.lastCases (motive := fun _ => Bool) (rp B i') (fun j' => B i' j') j) i

lemma ext_cc {k : ℕ} (B : Fin k → Fin k → Bool) (i j : Fin k) :
    ext B i.castSucc j.castSucc = B i j := by
  simp [ext]

lemma ext_cl {k : ℕ} (B : Fin k → Fin k → Bool) (i : Fin k) :
    ext B i.castSucc (Fin.last k) = rp B i := by
  simp [ext]

lemma ext_lc {k : ℕ} (B : Fin k → Fin k → Bool) (j : Fin k) :
    ext B (Fin.last k) j.castSucc = cp B j := by
  simp [ext]

lemma ext_ll {k : ℕ} (B : Fin k → Fin k → Bool) :
    ext B (Fin.last k) (Fin.last k) = cor B := by
  simp [ext]

lemma sum_rp {k : ℕ} (B : Fin k → Fin k → Bool) :
    (∑ i, (rp B i).toNat) % 2 = (∑ i, ∑ j, (B i j).toNat) % 2 := by
  simp_rw [rp_toNat]
  rw [← Finset.sum_nat_mod]

lemma sum_cp {k : ℕ} (B : Fin k → Fin k → Bool) :
    (∑ j, (cp B j).toNat) % 2 = (k + ∑ i, ∑ j, (B i j).toNat) % 2 := by
  simp_rw [cp_toNat]
  rw [← Finset.sum_nat_mod]
  have : ∑ j : Fin k, (1 + ∑ i, (B i j).toNat) = k + ∑ i, ∑ j, (B i j).toNat := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp
  rw [this]

lemma ext_row_cs {k : ℕ} (B : Fin k → Fin k → Bool) (i : Fin k) :
    rowSum (ext B) i.castSucc % 2 = 0 := by
  rw [rowSum_eq, Fin.sum_univ_castSucc]
  simp only [ext_cc, ext_cl]
  rw [rp_toNat]
  omega

lemma ext_row_last {k : ℕ} (B : Fin k → Fin k → Bool) :
    rowSum (ext B) (Fin.last k) % 2 = 0 := by
  rw [rowSum_eq, Fin.sum_univ_castSucc]
  simp only [ext_lc, ext_ll]
  rw [cor_toNat]
  omega

lemma ext_col_cs {k : ℕ} (B : Fin k → Fin k → Bool) (j : Fin k) :
    colSum (ext B) j.castSucc % 2 = 1 := by
  rw [colSum_eq, Fin.sum_univ_castSucc]
  simp only [ext_cc, ext_lc]
  rw [cp_toNat]
  omega

lemma ext_col_last {k : ℕ} (hk : Odd k) (B : Fin k → Fin k → Bool) :
    colSum (ext B) (Fin.last k) % 2 = 1 := by
  rw [colSum_eq, Fin.sum_univ_castSucc]
  simp only [ext_cl, ext_ll]
  rw [cor_toNat]
  have h1 := sum_rp B
  have h2 := sum_cp B
  have hk' := Nat.odd_iff.mp hk
  omega

lemma ext_row {k : ℕ} (B : Fin k → Fin k → Bool) (i : Fin (k + 1)) :
    rowSum (ext B) i % 2 = 0 := by
  induction i using Fin.lastCases with
  | last => exact ext_row_last B
  | cast i => exact ext_row_cs B i

lemma ext_col {k : ℕ} (hk : Odd k) (B : Fin k → Fin k → Bool) (j : Fin (k + 1)) :
    colSum (ext B) j % 2 = 1 := by
  induction j using Fin.lastCases with
  | last => exact ext_col_last hk B
  | cast j => exact ext_col_cs B j

lemma ext_mem {k : ℕ} (hk : Odd k) (B : Fin k → Fin k → Bool) :
    ext B ∈ (T (k + 1)).filter (fun A => Even (total A)) := by
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun i j h => ?_, ?_⟩
  · have h1 := ext_row B i
    have h2 := ext_col hk B j
    omega
  · unfold total
    rw [Nat.even_iff, Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => ext_row B i)]
    simp

lemma ext_inj {k : ℕ} : Function.Injective (ext (k := k)) := by
  intro B B' h
  funext i j
  have := congrFun (congrFun h i.castSucc) j.castSucc
  rwa [ext_cc, ext_cc] at this

lemma part2 (n : ℕ) (hn : Even n) (hpos : 0 < n) :
    2 ^ ((n - 1) ^ 2) ≤ ((T n).filter (fun A => Even (total A))).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : Odd k := by
    rcases hn with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  have hcard : Fintype.card (Fin k → Fin k → Bool) = 2 ^ ((k + 1 - 1) ^ 2) := by
    simp [← pow_mul, sq]
  rw [← hcard, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn (ext (k := k)) (fun B _ => ext_mem hk B)
    (fun B _ B' _ h => ext_inj h)

theorem OMA.solution : type_of% @OMA.S_mo_212568.main := by
  intro n
  exact ⟨part1 n, part2 n⟩
