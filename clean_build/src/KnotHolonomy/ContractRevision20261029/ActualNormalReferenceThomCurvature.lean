import KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature

/-!
The newly proved physical normal-reference Cartan identity is connected to the
already constructed ORIGINAL cutoff Thom form. The original minus sign in
T=-d(eta)/(2pi) produces the literal +2pi*omega*T*i(2P-Id) curvature correction.
This is a same-object native connection identity, prior to weak regularization
or any four-dimensional integral identity.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDConfiguration
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature

namespace KnotHolonomy.ContractRevision20261029.ActualNormalReferenceThomCurvature
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The original ambient cutoff Thom form evaluated on the ACTUAL derivative
of the same open complement inclusion. -/
def actualThomCoefficient (q : ASDGeometry.Complement S.completion)
    (v w : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) : ℝ :=
  letI := S.completion.ambientCharts
  rawGlobalThom S q.val ![
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q v,
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q w]

/-- The SAME physical reference acquires the actual cutoff Thom curvature
term, with the original orientation, 2pi factor, omega and native residue. -/
theorem normalReference_curvatureAction_thom
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ S.normalReduction.neighborhood) :
    curvatureAction S.bundle S.reference X Y s q =
      curvatureAction S.bundle (restrictedReference S hS) X Y s q +
        (2 * Real.pi * omega * actualThomCoefficient S q (X q) (Y q)) •
          restrictedResidue S q hq (s q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hT := rawGlobalThom_original_cartan_on_union S hS X Y hX hY q
    (show q.val ∈ normalChartRegion S from hS.angular.1 hq)
  change actualThomCoefficient S q (X q) (Y q) = _ at hT
  rw [normalReference_curvatureAction S hS s hs X Y hX hY q hq]
  rw [sub_eq_add_neg, ← neg_smul, hT]
  congr 1
  congr 1
  field_simp
  <;> ring

/-- The same equality at the ORIGINAL closed-graph native Cartan interface,
with its connection and test domains literally unchanged. -/
theorem normalReference_nativeCurvatureAction_thom
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ S.normalReduction.neighborhood) :
    ASDClosedGraph.nativeCurvatureAction S.bundle S.reference.val.val X Y s q =
      ASDClosedGraph.nativeCurvatureAction S.bundle (restrictedReference S hS).val.val X Y s q +
        (2 * Real.pi * omega * actualThomCoefficient S q (X q) (Y q)) •
          restrictedResidue S q hq (s q) :=
  normalReference_curvatureAction_thom S hS s hs X Y hX hY q hq

#print axioms normalReference_curvatureAction_thom
#print axioms normalReference_nativeCurvatureAction_thom
end KnotHolonomy.ContractRevision20261029.ActualNormalReferenceThomCurvature
end
