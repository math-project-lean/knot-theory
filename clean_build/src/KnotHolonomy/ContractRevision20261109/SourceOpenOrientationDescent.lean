/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license, preserved with the pinned source.
The open-inclusion proof is the required declaration from pinned d2083f0f
LocalDiffeomorph/OpenSubset.lean, reproduced in our namespace.  Descent
from arbitrary open patches below uses the actual inclusion derivatives.
-/
import KnotHolonomy.ContractRevision20261109.SourceLocalOrientationGlue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Module Bundle
open scoped Topology Manifold
namespace KnotHolonomy.ContractRevision20261109.SourceOpenOrientationDescent
open TauCeti.Manifold.Orientation SourceLocalOrientationGlue
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

theorem openInclusion_isLocalDiffeomorph (U : TopologicalSpace.Opens M) :
    IsLocalDiffeomorph I I 1 (Subtype.val : U → M) := fun x ↦ by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  let Φ : PartialDiffeomorph I I U M 1 :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := fun y hy ↦ by
        refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 ?_
        exact contMDiffWithinAt_id.congr (fun z hz ↦ e.right_inv hz) (e.right_inv hy) }
  exact Φ.isLocalDiffeomorphAt I I 1 (mem_univ x)

def openInclusionDerivative (U : TopologicalSpace.Opens M) (y : U) :
    TangentSpace I y ≃L[ℝ] TangentSpace I y.val :=
  (openInclusion_isLocalDiffeomorph I U y).mfderivToContinuousLinearEquiv one_ne_zero

theorem openInclusionDerivative_coe (U : TopologicalSpace.Opens M) (y : U) :
    (openInclusionDerivative I U y : TangentSpace I y →L[ℝ] TangentSpace I y.val) =
      mfderiv I I (Subtype.val : U → M) y := rfl

def openCarry (U : TopologicalSpace.Opens M)
    (o : TauCeti.Manifold.Orientation I U ι) (y : U) :
    _root_.Orientation ℝ (TangentSpace I y.val) ι :=
  _root_.Orientation.map ι (openInclusionDerivative I U y).toLinearEquiv (o.orientationAt y)

open Classical in
def openCarryExtension (U : TopologicalSpace.Opens M)
    (o : TauCeti.Manifold.Orientation I U ι) (y : M) :
    _root_.Orientation ℝ (TangentSpace I y) ι :=
  if hy : y ∈ U then openCarry I U o ⟨y,hy⟩
  else ((finBasisOfFinrankEq ℝ E o.card_eq.symm).reindex (Fintype.equivFin ι).symm).orientation

theorem openCarryExtension_inside (U : TopologicalSpace.Opens M)
    (o : TauCeti.Manifold.Orientation I U ι) (y : U) :
    openCarryExtension I U o y.val = openCarry I U o y := by
  simp only [openCarryExtension,y.property,dif_pos]

theorem openCarryExtension_locally_constant (U : TopologicalSpace.Opens M)
    (o : TauCeti.Manifold.Orientation I U ι) (a : U) :
    ∀ᶠ y in 𝓝 a.val, ∀ hy : y ∈ (trivializationAt E (TangentSpace I) a.val).baseSet,
      (trivializationAt E (TangentSpace I) a.val).mapOrientation ι hy
          (openCarryExtension I U o y) =
        (trivializationAt E (TangentSpace I) a.val).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' a.val)
          (openCarryExtension I U o a.val) := by
  apply locally_constant_carried_orientation (openInclusion_isLocalDiffeomorph I U a) o
  exact .of_forall fun z => ⟨openInclusionDerivative I U z,rfl,
    (openCarryExtension_inside I U o z).symm⟩

/-- Agreement on a dense set determines the carried orientation at every
point of an actual overlap, including boundary and branch points. -/
theorem openCarry_eq_of_dense (U V : TopologicalSpace.Opens M)
    (oU : TauCeti.Manifold.Orientation I U ι)
    (oV : TauCeti.Manifold.Orientation I V ι)
    (s : Set M) (hs : Dense s)
    (h : ∀ y ∈ s, ∀ (hyU : y ∈ U) (hyV : y ∈ V),
      openCarry I U oU ⟨y,hyU⟩ = openCarry I V oV ⟨y,hyV⟩)
    (a : M) (haU : a ∈ U) (haV : a ∈ V) :
    openCarry I U oU ⟨a,haU⟩ = openCarry I V oV ⟨a,haV⟩ := by
  let e := trivializationAt E (TangentSpace I) a
  have hea : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a
  have hN : ∀ᶠ y in 𝓝 a,
      y ∈ U ∧ y ∈ V ∧ y ∈ e.baseSet ∧
      (∀ hy : y ∈ e.baseSet, e.mapOrientation ι hy (openCarryExtension I U oU y) =
        e.mapOrientation ι hea (openCarryExtension I U oU a)) ∧
      (∀ hy : y ∈ e.baseSet, e.mapOrientation ι hy (openCarryExtension I V oV y) =
        e.mapOrientation ι hea (openCarryExtension I V oV a)) := by
    filter_upwards [U.isOpen.mem_nhds haU,V.isOpen.mem_nhds haV,e.open_baseSet.mem_nhds hea,
      openCarryExtension_locally_constant I U oU ⟨a,haU⟩,
      openCarryExtension_locally_constant I V oV ⟨a,haV⟩] with y hU hV he h1 h2
    exact ⟨hU,hV,he,h1,h2⟩
  obtain ⟨y,hyN,hyS⟩ := mem_closure_iff_nhds.mp (hs a) _ hN
  rcases hyN with ⟨hyU,hyV,hye,h1,h2⟩
  have hEq : openCarryExtension I U oU y = openCarryExtension I V oV y := by
    rw [openCarryExtension_inside I U oU ⟨y,hyU⟩,
      openCarryExtension_inside I V oV ⟨y,hyV⟩]
    exact h y hyS hyU hyV
  have haEq := (e.mapOrientation ι hea).injective
    ((h1 hye).symm.trans ((congrArg (e.mapOrientation ι hye) hEq).trans (h2 hye)))
  simpa only [openCarryExtension_inside I U oU ⟨a,haU⟩,
    openCarryExtension_inside I V oV ⟨a,haV⟩] using haEq

variable {J : Type*} (U : J → TopologicalSpace.Opens M)
  (o : ∀ j, TauCeti.Manifold.Orientation I (U j) ι)
  (hcover : ∀ y : M, ∃ j, y ∈ U j)
  (hcompat : ∀ j k y (hyj : y ∈ U j) (hyk : y ∈ U k),
    openCarry I (U j) (o j) ⟨y,hyj⟩ = openCarry I (U k) (o k) ⟨y,hyk⟩)

def openGluedOrientationAt (y : M) : _root_.Orientation ℝ (TangentSpace I y) ι :=
  openCarry I (U (hcover y).choose) (o (hcover y).choose) ⟨y,(hcover y).choose_spec⟩

include hcompat in
theorem openGluedOrientationAt_eq (j : J) (y : U j) :
    openGluedOrientationAt I U o hcover y.val = openCarry I (U j) (o j) y :=
  hcompat _ _ _ _ _

def orientationOfOpenCover (model : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = finrank ℝ E) : TauCeti.Manifold.Orientation I M ι :=
  ofVectorBundleOrientation model hι
    ⟨openGluedOrientationAt I U o hcover,fun a => by
      obtain ⟨j,hj⟩ := hcover a
      exact locally_constant_carried_orientation (openInclusion_isLocalDiffeomorph I (U j) ⟨a,hj⟩)
        (o j) (openGluedOrientationAt I U o hcover)
        (.of_forall fun y => ⟨openInclusionDerivative I (U j) y,rfl,
          (openGluedOrientationAt_eq I U o hcover hcompat j y).symm⟩)⟩

theorem orientationOfOpenCover_actual (model : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = finrank ℝ E) (j : J) (y : U j) :
    (orientationOfOpenCover I U o hcover hcompat model hι).orientationAt y.val =
      openCarry I (U j) (o j) y := by
  rw [orientationOfOpenCover,orientationAt_ofVectorBundleOrientation]
  change openGluedOrientationAt I U o hcover y.val = _
  exact openGluedOrientationAt_eq I U o hcover hcompat j y

theorem orientationOfOpenCover_inclusion (model : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = finrank ℝ E) (j : J) (y : U j) :
    IsOrientationPreservingAt (o j) (orientationOfOpenCover I U o hcover hcompat model hι)
      (Subtype.val : U j → M) y := by
  refine ⟨openInclusionDerivative I (U j) y,rfl,?_⟩
  exact (orientationOfOpenCover_actual I U o hcover hcompat model hι j y).symm

#print axioms openCarry_eq_of_dense
#print axioms orientationOfOpenCover
#print axioms orientationOfOpenCover_inclusion
end KnotHolonomy.ContractRevision20261109.SourceOpenOrientationDescent
