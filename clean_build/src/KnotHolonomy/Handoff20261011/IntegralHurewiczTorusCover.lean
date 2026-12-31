import KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Actual cylinder cover of the original period-one torus

The carrier is literally `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`, the original
Gauss source. Deleting a second-coordinate point gives an actual cylinder.
Its original projection is a homotopy equivalence because the actual punctured
circle is the open interval from the original quotient chart. The original
circle H2 vanishes by the proved singular sphere computation. Thus both cover
pieces have H2 zero and their H1 inclusions are injective. Original pair/excision
maps then give the actual H2 as the actual intersection-inclusion kernel.

The remaining intersection kernel calculation and orientation comparison with
the fixed B-minus-A cycle are not asserted here.
-/
noncomputable section
open CategoryTheory ContinuousMap Set Module Metric
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
open IntegralSingularLoopClass IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology

section Cylinder
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original second-coordinate cylinder, as an actual subset of the product. -/
def secondCylinder (V : Set Y) : Set (X × Y) := {q | q.2 ∈ V}

/-- The literal subtype/product homeomorphism; neither coordinate changes. -/
def secondCylinderHomeomorph (V : Set Y) :
    (secondCylinder (X := X) V) ≃ₜ X × V where
  toFun q := (q.val.1, ⟨q.val.2, q.property⟩)
  invFun q := ⟨(q.1, q.2.val), q.2.property⟩
  left_inv q := by cases q; rfl
  right_inv q := by rcases q with ⟨x, y, hy⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual first projection is a homotopy equivalence when the second factor is contractible. -/
def productContractibleHomotopyEquivZ (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace Y] : (X × Y) ≃ₕ X :=
  ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
    (Classical.choice (ContractibleSpace.hequiv_unit Y))).trans
      (Homeomorph.prodUnique X Unit).toHomotopyEquiv

@[simp] theorem productContractibleHomotopyEquivZ_apply [ContractibleSpace Y] (q : X × Y) :
    (productContractibleHomotopyEquivZ X Y).toFun q = q.1 := rfl

/-- Actual cylinder projection, with its homotopy inverse produced from the punctured factor. -/
def secondCylinderHomotopyEquivZ (V : Set Y) [ContractibleSpace V] :
    (secondCylinder (X := X) V) ≃ₕ X :=
  (secondCylinderHomeomorph V).toHomotopyEquiv.trans (productContractibleHomotopyEquivZ X V)

@[simp] theorem secondCylinderHomotopyEquivZ_apply (V : Set Y) [ContractibleSpace V]
    (q : secondCylinder (X := X) V) :
    (secondCylinderHomotopyEquivZ V).toFun q = q.val.1 := rfl

/-- Native integral singular homology of the actual cylinder under its actual projection. -/
def secondCylinderHnEquivZ (n : ℕ) (V : Set Y) [ContractibleSpace V] :
    HnZ n (secondCylinder (X := X) V) ≃ₗ[ℤ] HnZ n X :=
  homotopyEquivHnZLinearEquiv n (secondCylinderHomotopyEquivZ V)

/-- The original inclusion is injective on integral homology: its composite with projection is an equivalence. -/
theorem secondCylinder_inclusion_injectiveZ (n : ℕ) (V : Set Y) [ContractibleSpace V] :
    Function.Injective (integralSingularHomologyMap n
      (singularSubspaceInclusion (secondCylinder (X := X) V))) := by
  intro a b hab
  apply (secondCylinderHnEquivZ n V).injective
  change integralSingularHomologyMap n
      ((⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)).comp
        (singularSubspaceInclusion (secondCylinder (X := X) V))) a =
    integralSingularHomologyMap n
      ((⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)).comp
        (singularSubspaceInclusion (secondCylinder (X := X) V))) b
  rw [integralSingularHomologyMap_comp]
  change integralSingularHomologyMap n (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
      (integralSingularHomologyMap n (singularSubspaceInclusion (secondCylinder (X := X) V)) a) =
    integralSingularHomologyMap n (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
      (integralSingularHomologyMap n (singularSubspaceInclusion (secondCylinder (X := X) V)) b)
  rw [hab]

theorem secondCylinderHn_subsingletonZ (n : ℕ) (V : Set Y) [ContractibleSpace V]
    [Subsingleton (HnZ n X)] : Subsingleton (HnZ n (secondCylinder (X := X) V)) :=
  ⟨fun a b => (secondCylinderHnEquivZ n V).injective (Subsingleton.elim _ _)⟩

end Cylinder

/-- Exactly the original period-one quotient clock. -/
abbrev ClockZ := AddCircle (1 : ℝ)

/-- Exactly the original Gauss source carrier. -/
abbrev OriginalTorusZ := ClockZ × ClockZ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The actual complement of the original quotient point represented by a. -/
def clockPunctureZ (a : ℝ) : Set ClockZ := {((a : ℝ) : ClockZ)}ᶜ

/-- The original quotient chart identifies the actual puncture with its actual open interval. -/
def clockPunctureHomeomorphZ (a : ℝ) : Ioo a (a + 1) ≃ₜ clockPunctureZ a :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).toHomeomorphSourceTarget

/-- Contractibility is produced by that exact chart and interval convexity. -/
theorem clockPuncture_contractibleZ (a : ℝ) : ContractibleSpace (clockPunctureZ a) := by
  let : ContractibleSpace (Ioo a (a + 1)) :=
    (convex_Ioo a (a + 1)).contractibleSpace ⟨a + 1 / 2, by constructor <;> linarith⟩
  exact (clockPunctureHomeomorphZ a).symm.contractibleSpace

/-- Actual quotient-circle H2 vanishes by its original homeomorphism to the actual complex unit sphere. -/
theorem clockH2_subsingletonZ : Subsingleton (HnZ 2 ClockZ) := by
  let : Subsingleton (HnZ 2 Circle) :=
    integralSphereHomology_subsingleton 1 2 ℂ (by simp) (by decide) (by decide)
  let e := homotopyEquivHnZLinearEquiv 2 (AddCircle.homeomorphCircle (T := 1) one_ne_zero).toHomotopyEquiv
  exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

/-- The actual original torus cylinder with the second-coordinate quotient point deleted. -/
def originalTorusCylinderZ (a : ℝ) : Set OriginalTorusZ := secondCylinder (clockPunctureZ a)

theorem originalTorusCylinder_isOpenZ (a : ℝ) : IsOpen (originalTorusCylinderZ a) :=
  isOpen_compl_singleton.preimage continuous_snd

/-- Both actual cylinder H2 groups vanish; no contractibility of the cylinder is assumed. -/
theorem originalTorusCylinderH2_subsingletonZ (a : ℝ) :
    Subsingleton (HnZ 2 (originalTorusCylinderZ a)) := by
  let := clockPuncture_contractibleZ a
  let := clockH2_subsingletonZ
  exact secondCylinderHn_subsingletonZ 2 (clockPunctureZ a)

/-- The actual cylinder H1 inclusion is injective by its produced projection equivalence. -/
theorem originalTorusCylinderH1_inclusion_injectiveZ (a : ℝ) :
    Function.Injective (integralSingularHomologyMap 1
      (singularSubspaceInclusion (originalTorusCylinderZ a))) := by
  let := clockPuncture_contractibleZ a
  exact secondCylinder_inclusion_injectiveZ 1 (clockPunctureZ a)

/-- The two original quotient points at time 0 and time 1/2 are distinct. -/
theorem clock_half_ne_zeroZ : (((1 / 2 : ℝ) : ClockZ)) ≠ 0 := by
  intro h
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show (1 / 2 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)
    (show (0 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)).mp
      (show (((1 / 2 : ℝ) : ClockZ)) = ((0 : ℝ) : ClockZ) from h)
  norm_num at he

/-- The two actual puncture cylinders cover every original torus point. -/
theorem originalTorusCylinder_coverZ :
    originalTorusCylinderZ 0 ∪ originalTorusCylinderZ (1 / 2) = univ := by
  ext q
  simp only [mem_union, mem_univ, iff_true]
  change q.2 ≠ ((0 : ℝ) : ClockZ) ∨ q.2 ≠ ((1 / 2 : ℝ) : ClockZ)
  by_cases hq : q.2 = 0
  · right
    intro he
    exact clock_half_ne_zeroZ (he.symm.trans hq)
  · exact Or.inl hq

/-- Actual H2 of the original torus is the actual kernel of its intersection inclusion.
Every vanishing/injectivity/cover input is produced above on the exact original carrier. -/
def originalTorusH2KernelEquivZ :
    HnZ 2 OriginalTorusZ ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap 1
        (singularSubspaceInclusion
          (subspaceIntersection (originalTorusCylinderZ 0) (originalTorusCylinderZ (1 / 2))))) := by
  let : Subsingleton (integralSingularHomology (1 + 1) (originalTorusCylinderZ 0)) :=
    originalTorusCylinderH2_subsingletonZ 0
  let : Subsingleton (integralSingularHomology (1 + 1) (originalTorusCylinderZ (1 / 2))) :=
    originalTorusCylinderH2_subsingletonZ (1 / 2)
  exact integralCoverKernelEquivZ 1 (originalTorusCylinderZ 0) (originalTorusCylinderZ (1 / 2))
    (originalTorusCylinderH1_inclusion_injectiveZ 0)
    (originalTorusCylinder_isOpenZ 0) (originalTorusCylinder_isOpenZ (1 / 2))
    originalTorusCylinder_coverZ

end KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
