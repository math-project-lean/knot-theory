import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07Normalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07ImageQuotient
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-! Exact image preservation and descent on the existing relative singular
chain quotient.  Every operation below is obtained from the same normalization
on the original unnormalized rational chain complex. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1500000

open CategoryTheory Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.Relative

open KnotHolonomy.Geometry.SurfaceHomology
open Normalization

/-- The exact image of the original simplicial chain map in degree `n`. -/
def chainImage {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    Submodule ℚ ((Y.chainComplex rationalCoefficient).X n) :=
  LinearMap.range ((SSet.chainComplexMap f rationalCoefficient).f n).hom

theorem d_preserves_chainImage {X Y : SSet.{0}} (f : X ⟶ Y) (i j : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X i) (hz : z ∈ chainImage f i) :
    (Y.chainComplex rationalCoefficient).d i j z ∈ chainImage f j := by
  rcases hz with ⟨w, hw⟩
  change (SSet.chainComplexMap f rationalCoefficient).f i w = z at hw
  subst z
  refine ⟨(X.chainComplex rationalCoefficient).d i j w, ?_⟩
  exact (congrArg
    (fun L : (X.chainComplex rationalCoefficient).X i ⟶
      (Y.chainComplex rationalCoefficient).X j => L w)
    ((SSet.chainComplexMap f rationalCoefficient).comm i j)).symm

/-- Naturality preserves the literal inclusion image, without replacing it by
chains on a union or by an auxiliary chain representation. -/
theorem p_preserves_chainImage {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X n) (hz : z ∈ chainImage f n) :
    (p Y).f n z ∈ chainImage f n := by
  rcases hz with ⟨w, hw⟩
  change (SSet.chainComplexMap f rationalCoefficient).f n w = z at hw
  subst z
  refine ⟨(p X).f n w, ?_⟩
  exact (congrArg
    (fun L : X.chainComplex rationalCoefficient ⟶ Y.chainComplex rationalCoefficient =>
      L.f n w) (p_naturality f)).symm

/-- The natural homotopy preserves the same actual image, including its degree
shift.  This is stronger than a support statement only for generators. -/
theorem H_preserves_chainImage {X Y : SSet.{0}} (f : X ⟶ Y) (i j : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X i) (hz : z ∈ chainImage f i) :
    H Y i j z ∈ chainImage f j := by
  rcases hz with ⟨w, hw⟩
  change (SSet.chainComplexMap f rationalCoefficient).f i w = z at hw
  subst z
  refine ⟨H X i j w, ?_⟩
  exact (congrArg
    (fun L : (X.chainComplex rationalCoefficient).X i ⟶
      (Y.chainComplex rationalCoefficient).X j => L w) (H_naturality f i j)).symm

/-- Finite sum of the actual image submodules. -/
def finiteImageSum {α : Type*} {Y : SSet.{0}} (s : Finset α)
    (X : α → SSet.{0}) (f : ∀ a, X a ⟶ Y) (n : ℕ) :
    Submodule ℚ ((Y.chainComplex rationalCoefficient).X n) :=
  ⨆ a ∈ s, chainImage (f a) n

theorem d_preserves_finiteImageSum {α : Type*} {Y : SSet.{0}} (s : Finset α)
    (X : α → SSet.{0}) (f : ∀ a, X a ⟶ Y) (i j : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X i)
    (hz : z ∈ finiteImageSum s X f i) :
    (Y.chainComplex rationalCoefficient).d i j z ∈ finiteImageSum s X f j := by
  have hle : finiteImageSum s X f i ≤
      Submodule.comap ((Y.chainComplex rationalCoefficient).d i j).hom
        (finiteImageSum s X f j) := by
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    intro u hu
    have hmem : chainImage (f a) j ≤ finiteImageSum s X f j :=
      le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    exact hmem (d_preserves_chainImage (f a) i j u hu)
  exact hle hz

theorem p_preserves_finiteImageSum {α : Type*} {Y : SSet.{0}} (s : Finset α)
    (X : α → SSet.{0}) (f : ∀ a, X a ⟶ Y) (n : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X n)
    (hz : z ∈ finiteImageSum s X f n) :
    (p Y).f n z ∈ finiteImageSum s X f n := by
  have hle : finiteImageSum s X f n ≤
      Submodule.comap ((p Y).f n).hom (finiteImageSum s X f n) := by
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    intro u hu
    have hmem : chainImage (f a) n ≤ finiteImageSum s X f n :=
      le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    exact hmem (p_preserves_chainImage (f a) n u hu)
  exact hle hz

theorem H_preserves_finiteImageSum {α : Type*} {Y : SSet.{0}} (s : Finset α)
    (X : α → SSet.{0}) (f : ∀ a, X a ⟶ Y) (i j : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X i)
    (hz : z ∈ finiteImageSum s X f i) :
    H Y i j z ∈ finiteImageSum s X f j := by
  have hle : finiteImageSum s X f i ≤
      Submodule.comap (H Y i j).hom (finiteImageSum s X f j) := by
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    intro u hu
    have hmem : chainImage (f a) j ≤ finiteImageSum s X f j :=
      le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    exact hmem (H_preserves_chainImage (f a) i j u hu)
  exact hle hz

theorem p_preserves_sum {X X' Y : SSet.{0}} (f : X ⟶ Y) (g : X' ⟶ Y) (n : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X n)
    (hz : z ∈ chainImage f n ⊔ chainImage g n) :
    (p Y).f n z ∈ chainImage f n ⊔ chainImage g n := by
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
  change ((p Y).f n).hom (u + v) ∈ _
  rw [map_add]
  exact Submodule.mem_sup.mpr
    ⟨_, p_preserves_chainImage f n u hu, _, p_preserves_chainImage g n v hv, rfl⟩

theorem d_preserves_sum {X X' Y : SSet.{0}} (f : X ⟶ Y) (g : X' ⟶ Y) (i j : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X i)
    (hz : z ∈ chainImage f i ⊔ chainImage g i) :
    (Y.chainComplex rationalCoefficient).d i j z ∈ chainImage f j ⊔ chainImage g j := by
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
  change ((Y.chainComplex rationalCoefficient).d i j).hom (u + v) ∈ _
  rw [map_add]
  exact Submodule.mem_sup.mpr
    ⟨_, d_preserves_chainImage f i j u hu, _, d_preserves_chainImage g i j v hv, rfl⟩

theorem H_preserves_sum {X X' Y : SSet.{0}} (f : X ⟶ Y) (g : X' ⟶ Y) (i j : ℕ)
    (z : (Y.chainComplex rationalCoefficient).X i)
    (hz : z ∈ chainImage f i ⊔ chainImage g i) :
    H Y i j z ∈ chainImage f j ⊔ chainImage g j := by
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
  change (H Y i j).hom (u + v) ∈ _
  rw [map_add]
  exact Submodule.mem_sup.mpr
    ⟨_, H_preserves_chainImage f i j u hu, _, H_preserves_chainImage g i j v hv, rfl⟩

section ActualPair

variable (P : SSetPair.{0})

/-- The normalization on the original existing relative chain object.  Its
definition uses that object's original cokernel map. -/
def relativeP : P.chainComplex rationalCoefficient ⟶ P.chainComplex rationalCoefficient :=
  (CokernelCofork.IsColimit.desc'
    (P.isColimitCokernelCoforkChainComplex rationalCoefficient)
    (p P.right ≫ P.chainComplexπ rationalCoefficient) (by
      rw [← Category.assoc, p_naturality (X := P.left) (Y := P.right) P.hom, Category.assoc,
        P.chainComplex_condition, comp_zero])).1

@[reassoc]
theorem π_relativeP :
    P.chainComplexπ rationalCoefficient ≫ relativeP P =
      p P.right ≫ P.chainComplexπ rationalCoefficient :=
  (CokernelCofork.IsColimit.desc'
    (P.isColimitCokernelCoforkChainComplex rationalCoefficient)
    (p P.right ≫ P.chainComplexπ rationalCoefficient) (by
      rw [← Category.assoc, p_naturality (X := P.left) (Y := P.right) P.hom, Category.assoc,
        P.chainComplex_condition, comp_zero])).2

theorem relativeP_idempotent : relativeP P ≫ relativeP P = relativeP P := by
  apply (cancel_epi (P.chainComplexπ rationalCoefficient)).mp
  rw [← Category.assoc, π_relativeP, Category.assoc, π_relativeP,
    ← Category.assoc, p_idempotent]

theorem inclusion_H_π (i j : ℕ) :
    (SSet.chainComplexMap P.hom rationalCoefficient).f i ≫ H P.right i j ≫
      (P.chainComplexπ rationalCoefficient).f j = 0 := by
  rw [← Category.assoc, H_naturality (X := P.left) (Y := P.right) P.hom i j, Category.assoc,
    P.chainComplex_condition_f, comp_zero]

/-- The actual homotopy descends on the original `SSetPair.chainComplex`.
No quotient replacement and no new contraction hypothesis occurs here. -/
def relativeHomotopy : Homotopy (𝟙 (P.chainComplex rationalCoefficient)) (relativeP P) :=
  Homotopy.descCokernel (homotopy P.right)
    (SSet.chainComplexMap P.hom rationalCoefficient)
    (P.chainComplexπ rationalCoefficient) (P.chainComplexπ rationalCoefficient)
    (P.chainComplex_condition_f rationalCoefficient)
    (P.isColimitCokernelCoforkChainComplexX rationalCoefficient)
    (inclusion_H_π P) (by simp) (π_relativeP P)

/-- Readback of the descended operator along the original quotient map. -/
theorem π_relativeH (i j : ℕ) :
    (P.chainComplexπ rationalCoefficient).f i ≫ (relativeHomotopy P).hom i j =
      H P.right i j ≫ (P.chainComplexπ rationalCoefficient).f j :=
  Homotopy.π_descCokernel_hom (homotopy P.right)
    (SSet.chainComplexMap P.hom rationalCoefficient)
    (P.chainComplexπ rationalCoefficient) (P.chainComplexπ rationalCoefficient)
    (P.chainComplex_condition_f rationalCoefficient)
    (P.isColimitCokernelCoforkChainComplexX rationalCoefficient)
    (inclusion_H_π P) (by simp) (π_relativeP P) i j

/-- Degree-zero relative homotopy equation on the original quotient. -/
theorem relative_equation_zero (z : (P.chainComplex rationalCoefficient).X 0) :
    z - (relativeP P).f 0 z =
      (P.chainComplex rationalCoefficient).d 1 0 ((relativeHomotopy P).hom 0 1 z) := by
  have h := Homotopy.comm_zero_apply (relativeHomotopy P) z
  change z = _ + (relativeP P).f 0 z at h
  exact sub_eq_iff_eq_add.mpr h

/-- Every positive degree uses the original relative differential. -/
theorem relative_equation_succ (n : ℕ)
    (z : (P.chainComplex rationalCoefficient).X (n + 1)) :
    z - (relativeP P).f (n + 1) z =
      (relativeHomotopy P).hom n (n + 1)
          ((P.chainComplex rationalCoefficient).d (n + 1) n z) +
      (P.chainComplex rationalCoefficient).d (n + 2) (n + 1)
          ((relativeHomotopy P).hom (n + 1) (n + 2) z) := by
  have h := Homotopy.comm_succ_apply (relativeHomotopy P) n z
  change z = _ + (relativeP P).f (n + 1) z at h
  exact sub_eq_iff_eq_add.mpr h

end ActualPair

section FiniteQuotient

variable {α : Type*} {Y : SSet.{0}} (s : Finset α)
  (X : α → SSet.{0}) (f : ∀ a, X a ⟶ Y)

def finiteSumDifferentialStable : ImageQuotient.DifferentialStable
    (Y.chainComplex rationalCoefficient) (finiteImageSum s X f) :=
  fun i j z hz => d_preserves_finiteImageSum s X f i j z hz

/-- Quotient by the finite sum of actual inclusion images, not by chains on
their union. -/
def finiteQuotient : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ImageQuotient.complex (Y.chainComplex rationalCoefficient) (finiteImageSum s X f)
    (finiteSumDifferentialStable s X f)

def finiteQuotientπ : Y.chainComplex rationalCoefficient ⟶ finiteQuotient s X f :=
  ImageQuotient.π (Y.chainComplex rationalCoefficient) (finiteImageSum s X f)
    (finiteSumDifferentialStable s X f)

def finiteQuotientP : finiteQuotient s X f ⟶ finiteQuotient s X f :=
  ImageQuotient.map (Y.chainComplex rationalCoefficient) (finiteImageSum s X f)
    (finiteSumDifferentialStable s X f) (p Y)
    (fun i z hz => p_preserves_finiteImageSum s X f i z hz)

@[reassoc]
theorem finiteQuotientπ_P :
    finiteQuotientπ s X f ≫ finiteQuotientP s X f = p Y ≫ finiteQuotientπ s X f :=
  ImageQuotient.π_map ..

def finiteQuotientHomotopy : Homotopy (𝟙 (finiteQuotient s X f)) (finiteQuotientP s X f) :=
  (Homotopy.ofEq (ImageQuotient.map_id (Y.chainComplex rationalCoefficient)
    (finiteImageSum s X f) (finiteSumDifferentialStable s X f)
    (fun _ z hz => hz)).symm).trans
    (ImageQuotient.homotopy (Y.chainComplex rationalCoefficient) (finiteImageSum s X f)
      (finiteSumDifferentialStable s X f) (𝟙 _) (p Y)
      (fun _ z hz => hz) (fun i z hz => p_preserves_finiteImageSum s X f i z hz)
      (homotopy Y) (fun i j z hz => H_preserves_finiteImageSum s X f i j z hz))

theorem finiteQuotientπ_H (i j : ℕ) :
    (finiteQuotientπ s X f).f i ≫ (finiteQuotientHomotopy s X f).hom i j =
      H Y i j ≫ (finiteQuotientπ s X f).f j := by
  simpa [finiteQuotientHomotopy, finiteQuotientπ, finiteQuotient, ImageQuotient.homotopy, H] using
    ImageQuotient.π_operator (Y.chainComplex rationalCoefficient) (finiteImageSum s X f)
      (finiteSumDifferentialStable s X f) i j (H Y i j)
      (fun z hz => H_preserves_finiteImageSum s X f i j z hz)

end FiniteQuotient

section SumQuotient

variable {X X' Y : SSet.{0}} (f : X ⟶ Y) (g : X' ⟶ Y)

def sumDifferentialStable : ImageQuotient.DifferentialStable
    (Y.chainComplex rationalCoefficient) (fun i => chainImage f i ⊔ chainImage g i) :=
  fun i j z hz => d_preserves_sum f g i j z hz

def sumQuotient : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ImageQuotient.complex (Y.chainComplex rationalCoefficient)
    (fun i => chainImage f i ⊔ chainImage g i) (sumDifferentialStable f g)

def sumQuotientπ : Y.chainComplex rationalCoefficient ⟶ sumQuotient f g :=
  ImageQuotient.π (Y.chainComplex rationalCoefficient)
    (fun i => chainImage f i ⊔ chainImage g i) (sumDifferentialStable f g)

def sumQuotientP : sumQuotient f g ⟶ sumQuotient f g :=
  ImageQuotient.map (Y.chainComplex rationalCoefficient)
    (fun i => chainImage f i ⊔ chainImage g i) (sumDifferentialStable f g) (p Y)
    (fun i z hz => p_preserves_sum f g i z hz)

@[reassoc]
theorem sumQuotientπ_P :
    sumQuotientπ f g ≫ sumQuotientP f g = p Y ≫ sumQuotientπ f g :=
  ImageQuotient.π_map ..

def sumQuotientHomotopy : Homotopy (𝟙 (sumQuotient f g)) (sumQuotientP f g) :=
  (Homotopy.ofEq (ImageQuotient.map_id (Y.chainComplex rationalCoefficient)
    (fun i => chainImage f i ⊔ chainImage g i) (sumDifferentialStable f g)
    (fun _ z hz => hz)).symm).trans
    (ImageQuotient.homotopy (Y.chainComplex rationalCoefficient)
      (fun i => chainImage f i ⊔ chainImage g i) (sumDifferentialStable f g)
      (𝟙 _) (p Y) (fun _ z hz => hz) (fun i z hz => p_preserves_sum f g i z hz)
      (homotopy Y) (fun i j z hz => H_preserves_sum f g i j z hz))

theorem sumQuotientπ_H (i j : ℕ) :
    (sumQuotientπ f g).f i ≫ (sumQuotientHomotopy f g).hom i j =
      H Y i j ≫ (sumQuotientπ f g).f j := by
  simpa [sumQuotientHomotopy, sumQuotientπ, sumQuotient, ImageQuotient.homotopy, H] using
    ImageQuotient.π_operator (Y.chainComplex rationalCoefficient)
      (fun i => chainImage f i ⊔ chainImage g i) (sumDifferentialStable f g)
      i j (H Y i j) (fun z hz => H_preserves_sum f g i j z hz)

end SumQuotient

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.Relative
