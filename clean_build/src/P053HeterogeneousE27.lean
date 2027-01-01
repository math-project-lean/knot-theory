import P053E27Family

/-! A family may use the retained atlas and the two original product atlases
without replacing any of them. `ofAtlas` stores exactly the existing E27
call, with only its proved dimension equality transported to the common
Fourier chart type. Actual callers use this constructor in every slot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
open Set Function
open scoped Matrix.Norms.Elementwise Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038.Cutoffs P038.SignedFourier
namespace P053.HeterogeneousE27

structure LocalCall (d r : ℕ) where
  graph : (s : ℤ) → Chart d r s → Chart d r s → Prop
  inner : (s : ℤ) → Chart d r s →L[ℝ] Chart d r s
  constant : ℤ → ℝ
  constant_nonneg : ∀ s, 0 ≤ constant s
  value : (s : ℤ) → Chart d r s → Chart d r s → Chart d r (s+1)
  value_bound : ∀ s u f, ‖value s u f‖ ≤ constant s * (‖f‖+‖u‖)
  value_distribution : ∀ s u f, graph s u f → ∀ g : P046.SignedTests.Test d r,
    P046.SignedTests.distribution d r (s+1) (value s u f) g =
      P046.SignedTests.distribution d r s (inner s u) g

section Atlas
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {d r : ℕ}
  (c : NestedCutoffs A i K)
  (C : Fin A.dimension → A.Model → P046.Composition.RealMat r)
  (hC : ∀ a, ContDiffOn ℝ ∞ (C a) (A.domain i))
  (hInv : ∀ x ∈ A.domain i, ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients C) x ξ).det)
  (Z : A.Model → P046.Composition.RealMat r)
  (hZ : ContDiffOn ℝ ∞ Z (A.domain i))

/-- Every field is the original E27 producer. No estimate is supplied here. -/
def ofAtlas (hdim : A.dimension = d) : LocalCall d r := by
  subst d
  exact {
    graph := E27.OriginalGraph c C hC Z hZ
    inner := fun s => c.inner.signedMultiplier r s
    constant := E27.localConstant c C hC hInv Z hZ
    constant_nonneg := E27.localConstant_nonneg c C hC hInv Z hZ
    value := E27.localizedValue c C hC hInv Z hZ
    value_bound := E27.localizedValue_bound c C hC hInv Z hZ
    value_distribution := E27.localizedValue_distribution c C hC hInv Z hZ }

theorem ofAtlas_value (s : ℤ) (u f : Chart A.dimension r s) :
    (ofAtlas c C hC hInv Z hZ rfl).value s u f =
      E27.localizedValue c C hC hInv Z hZ s u f := rfl

theorem ofAtlas_constant (s : ℤ) :
    (ofAtlas c C hC hInv Z hZ rfl).constant s =
      E27.localConstant c C hC hInv Z hZ s := rfl

theorem ofAtlas_graph (s : ℤ) (u f : Chart A.dimension r s) :
    (ofAtlas c C hC hInv Z hZ rfl).graph s u f ↔
      E27.OriginalGraph c C hC Z hZ s u f := Iff.rfl
end Atlas

universe u
variable {ι : Type u} {d r : ℕ} (P : ι → LocalCall d r)

abbrev Family (ι : Type u) (d r : ℕ) (s : ℤ) := lp (fun _ : ι => Chart d r s) 2

def values (s : ℤ) (w f : Family ι d r s) : ι → Chart d r (s+1) :=
  fun j => (P j).value s (w j) (f j)

theorem values_bound (s : ℤ) (w f : Family ι d r s)
    (B : ℝ) (hB : ∀ j, (P j).constant s ≤ B) (j : ι) :
    ‖values P s w f j‖ ≤ B * (‖f j‖+‖w j‖) :=
  ((P j).value_bound s (w j) (f j)).trans
    (mul_le_mul_of_nonneg_right (hB j) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- The common bound is the proved original finite-profile bound. In a
product family it need not bound the arbitrary stored localConstant. -/
def family (s : ℤ) (w f : Family ι d r s)
    (B : ℝ) (hB : ∀ j (u v : Chart d r s), ‖(P j).value s u v‖ ≤ B * (‖v‖+‖u‖)) :
    Family ι d r (s+1) :=
  HilbertAssembly.family f w (values P s w f) B (fun j => hB j (w j) (f j))

@[simp] theorem family_apply (s : ℤ) (w f : Family ι d r s)
    (B : ℝ) (hB : ∀ j (u v : Chart d r s), ‖(P j).value s u v‖ ≤ B * (‖v‖+‖u‖)) (j : ι) :
    family P s w f B hB j = (P j).value s (w j) (f j) := rfl

theorem component_distribution (s : ℤ) (w f : Family ι d r s)
    (B : ℝ) (hB : ∀ j (u v : Chart d r s), ‖(P j).value s u v‖ ≤ B * (‖v‖+‖u‖))
    (hgraph : ∀ j, (P j).graph s (w j) (f j))
    (j : ι) (g : P046.SignedTests.Test d r) :
    P046.SignedTests.distribution d r (s+1) (family P s w f B hB j) g =
      P046.SignedTests.distribution d r s ((P j).inner s (w j)) g :=
  (P j).value_distribution s (w j) (f j) (hgraph j) g

theorem family_norm (s : ℤ) (w f : Family ι d r s)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ j (u v : Chart d r s), ‖(P j).value s u v‖ ≤ B * (‖v‖+‖u‖)) :
    ‖family P s w f B hB‖ ≤ B * (‖f‖+‖w‖) :=
  HilbertAssembly.family_norm f w _ B hB0 _

def finiteConstant [Fintype ι] (s : ℤ) : ℝ := ∑ j, (P j).constant s

theorem finiteConstant_nonneg [Fintype ι] (s : ℤ) : 0 ≤ finiteConstant P s :=
  Finset.sum_nonneg (fun j _ => (P j).constant_nonneg s)

theorem le_finiteConstant [Fintype ι] (s : ℤ) (j : ι) :
    (P j).constant s ≤ finiteConstant P s := by
  classical
  exact Finset.single_le_sum (fun j _ => (P j).constant_nonneg s) (Finset.mem_univ j)

#print axioms ofAtlas
#print axioms ofAtlas_value
#print axioms component_distribution
#print axioms family_norm
end P053.HeterogeneousE27
