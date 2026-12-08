import OMAStatements.S_mo_355250

open OMA.S_mo_355250

namespace Q4Aux

def Q4 : Type := ℚ × ℚ × ℚ × ℚ

instance : AddCommGroup Q4 := inferInstanceAs (AddCommGroup (ℚ × ℚ × ℚ × ℚ))
instance : Module ℚ Q4 := inferInstanceAs (Module ℚ (ℚ × ℚ × ℚ × ℚ))
instance : Module.Finite ℚ Q4 := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ × ℚ × ℚ))

def mk4 (a b c d : ℚ) : Q4 := (a, b, c, d)

def q1 (x : Q4) : ℚ := x.1
def q2 (x : Q4) : ℚ := x.2.1
def q3 (x : Q4) : ℚ := x.2.2.1
def q4 (x : Q4) : ℚ := x.2.2.2

theorem ext4 {x y : Q4} (h1 : q1 x = q1 y) (h2 : q2 x = q2 y) (h3 : q3 x = q3 y)
    (h4 : q4 x = q4 y) : x = y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp only [q1, q2, q3, q4] at *
  subst h1 h2 h3 h4
  rfl

@[simp] theorem q1_mk (a b c d : ℚ) : q1 (mk4 a b c d) = a := rfl
@[simp] theorem q2_mk (a b c d : ℚ) : q2 (mk4 a b c d) = b := rfl
@[simp] theorem q3_mk (a b c d : ℚ) : q3 (mk4 a b c d) = c := rfl
@[simp] theorem q4_mk (a b c d : ℚ) : q4 (mk4 a b c d) = d := rfl
@[simp] theorem q1_zero : q1 (0 : Q4) = 0 := rfl
@[simp] theorem q2_zero : q2 (0 : Q4) = 0 := rfl
@[simp] theorem q3_zero : q3 (0 : Q4) = 0 := rfl
@[simp] theorem q4_zero : q4 (0 : Q4) = 0 := rfl
@[simp] theorem q1_neg (x : Q4) : q1 (-x) = -q1 x := rfl
@[simp] theorem q2_neg (x : Q4) : q2 (-x) = -q2 x := rfl
@[simp] theorem q3_neg (x : Q4) : q3 (-x) = -q3 x := rfl
@[simp] theorem q4_neg (x : Q4) : q4 (-x) = -q4 x := rfl
@[simp] theorem q1_add (x y : Q4) : q1 (x + y) = q1 x + q1 y := rfl
@[simp] theorem q2_add (x y : Q4) : q2 (x + y) = q2 x + q2 y := rfl
@[simp] theorem q3_add (x y : Q4) : q3 (x + y) = q3 x + q3 y := rfl
@[simp] theorem q4_add (x y : Q4) : q4 (x + y) = q4 x + q4 y := rfl
@[simp] theorem q1_smul (r : ℚ) (x : Q4) : q1 (r • x) = r * q1 x := rfl
@[simp] theorem q2_smul (r : ℚ) (x : Q4) : q2 (r • x) = r * q2 x := rfl
@[simp] theorem q3_smul (r : ℚ) (x : Q4) : q3 (r • x) = r * q3 x := rfl
@[simp] theorem q4_smul (r : ℚ) (x : Q4) : q4 (r • x) = r * q4 x := rfl

def mul (x y : Q4) : Q4 :=
  mk4 (q1 x * q1 y) (q1 x * q2 y + q2 x * q1 y) (q1 x * q3 y + q3 x * q1 y)
    (q1 x * q4 y + q4 x * q1 y + q2 x * q3 y + 2 * q3 x * q2 y)

@[simp] theorem q1_mul (x y : Q4) : q1 (mul x y) = q1 x * q1 y := rfl
@[simp] theorem q2_mul (x y : Q4) : q2 (mul x y) = q1 x * q2 y + q2 x * q1 y := rfl
@[simp] theorem q3_mul (x y : Q4) : q3 (mul x y) = q1 x * q3 y + q3 x * q1 y := rfl
@[simp] theorem q4_mul (x y : Q4) :
    q4 (mul x y) = q1 x * q4 y + q4 x * q1 y + q2 x * q3 y + 2 * q3 x * q2 y := rfl

theorem mul_assoc' (x y z : Q4) : mul (mul x y) z = mul x (mul y z) := by
  apply ext4 <;> simp <;> ring

theorem one_mul' (x : Q4) : mul (mk4 1 0 0 0) x = x := by
  apply ext4 <;> simp

theorem mul_one' (x : Q4) : mul x (mk4 1 0 0 0) = x := by
  apply ext4 <;> simp

theorem left_distrib' (x y z : Q4) : mul x (y + z) = mul x y + mul x z := by
  apply ext4 <;> simp <;> ring

theorem right_distrib' (x y z : Q4) : mul (x + y) z = mul x z + mul y z := by
  apply ext4 <;> simp <;> ring

theorem zero_mul' (x : Q4) : mul 0 x = 0 := by
  apply ext4 <;> simp

theorem mul_zero' (x : Q4) : mul x 0 = 0 := by
  apply ext4 <;> simp

def natC (n : ℕ) : Q4 := mk4 n 0 0 0

instance : NatCast Q4 := ⟨natC⟩

@[simp] theorem q1_nat (n : ℕ) : q1 (n : Q4) = n := rfl
@[simp] theorem q2_nat (n : ℕ) : q2 (n : Q4) = 0 := rfl
@[simp] theorem q3_nat (n : ℕ) : q3 (n : Q4) = 0 := rfl
@[simp] theorem q4_nat (n : ℕ) : q4 (n : Q4) = 0 := rfl

instance : Ring Q4 :=
  { (inferInstance : AddCommGroup Q4) with
    mul := mul
    one := mk4 1 0 0 0
    natCast := Nat.cast
    natCast_zero := by apply ext4 <;> simp
    natCast_succ := fun n => by apply ext4 <;> simp <;> rfl
    intCast := fun n => mk4 n 0 0 0
    intCast_ofNat := fun n => by apply ext4 <;> simp
    intCast_negSucc := fun n => by
      apply ext4 <;> simp
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one'
    left_distrib := left_distrib'
    right_distrib := right_distrib'
    zero_mul := zero_mul'
    mul_zero := mul_zero' }

@[simp] theorem q1_one : q1 (1 : Q4) = 1 := rfl
@[simp] theorem q2_one : q2 (1 : Q4) = 0 := rfl
@[simp] theorem q3_one : q3 (1 : Q4) = 0 := rfl
@[simp] theorem q4_one : q4 (1 : Q4) = 0 := rfl

theorem mulQ (x y : Q4) : x * y = mul x y := rfl

instance : Algebra ℚ Q4 :=
  Algebra.ofModule
    (fun r x y => by apply ext4 <;> simp [mulQ] <;> ring)
    (fun r x y => by apply ext4 <;> simp [mulQ] <;> ring)

def fQ : Q4 →ₗ[ℚ] ℚ where
  toFun := q4
  map_add' := q4_add
  map_smul' := fun r x => q4_smul r x

theorem one_ne : (1 : Q4) ≠ 0 := by
  intro h
  have := congrArg q1 h
  simp at this

theorem isUnit_of (a : Q4) (h : q1 a ≠ 0) : IsUnit a := by
  rw [isUnit_iff_exists]
  refine ⟨mk4 (q1 a)⁻¹ (-(q2 a) / (q1 a)^2) (-(q3 a) / (q1 a)^2)
    (-(q4 a) / (q1 a)^2 + 3 * q2 a * q3 a / (q1 a)^3), ?_, ?_⟩
  · apply ext4 <;> simp [mulQ] <;> field_simp <;> ring
  · apply ext4 <;> simp [mulQ] <;> field_simp <;> ring

instance : Nontrivial Q4 := ⟨⟨1, 0, one_ne⟩⟩

theorem local_aux (a b : Q4) (hab : a + b = 1) : IsUnit a ∨ IsUnit b := by
  have h : q1 a + q1 b = 1 := by
    have := congrArg q1 hab
    simpa using this
  by_cases ha : q1 a = 0
  · right
    apply isUnit_of
    intro hb
    rw [ha, hb] at h
    norm_num at h
  · left
    exact isUnit_of a ha

instance : IsLocalRing Q4 := { isUnit_or_isUnit_of_add_one := fun {a b} hab => local_aux a b hab }

theorem right_ideal (I : Submodule Q4ᵐᵒᵖ Q4) (hI : ∀ x ∈ I, fQ x = 0) : I = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have key : ∀ r : Q4, fQ (x * r) = 0 := fun r => by
    apply hI
    have := I.smul_mem (MulOpposite.op r) hx
    simpa [Submodule.smul_def] using this
  have h1 := key (mk4 0 0 0 1)
  have h2 := key (mk4 0 0 1 0)
  have h3 := key (mk4 0 1 0 0)
  have h4 := key (mk4 1 0 0 0)
  simp [fQ, mulQ] at h1 h2 h3 h4
  apply ext4
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4

end Q4Aux

open Q4Aux in
theorem OMA.solution : type_of% @OMA.S_mo_355250.main := by
  refine ⟨Q4, inferInstance, inferInstance, inferInstance, fQ, inferInstance, right_ideal,
    mk4 0 1 1 0, mk4 0 1 (-2) 0, ?_, ?_⟩
  · simp [fQ, mulQ]
  · simp [fQ, mulQ]
    norm_num
