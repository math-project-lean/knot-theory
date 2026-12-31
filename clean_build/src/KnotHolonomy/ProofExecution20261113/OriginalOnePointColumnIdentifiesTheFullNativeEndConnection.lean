import KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature

noncomputable section

open Set Filter Function Manifold Bundle Matrix ContinuousLinearMap
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113
open B2853NativeDeterminantFrame

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

open OriginalNativeCompactInteriorHolonomyEnergy (P)
open OriginalTheTrueSpatialTransportHasOneCommonPhysicalCoefficientOnTheWholeOpenCollar
open KnotHolonomy.Dots.Development.FlatCorrespondence
open private restrictedFrame complementFrameDomain from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private endSlice sliceParameter endMatrix endMatrix_action coreConnection_apply endUnitary_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private endOffAxis_iff endOffAxis_open endPointExt endPointExt_eq endPointExt_smooth
  endPointExt_derivative modelAction modelAction_mul from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private basis_entry from
  KnotHolonomy.ProofExecution20261113.OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns
open private action_eq_frameOp from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePointColumnIdentifiesTheFullNativeEndConnection

universe u

section Columns

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The domain of the common coefficient contains every actual end point.
The time used in the slice is the point's own positive time. -/
private theorem point_in_slice (G : Completion.Geometry disk) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    ∃ r : Completion.PositiveTime, ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side),
      ASDGeometry.endPoint G side p hp = endSlice G side r x := by
  let x : Complement (ASDGeometry.endKnot (K := Knot) side) :=
    ⟨p.1,(endOffAxis_iff G side p).mp hp⟩
  refine ⟨p.2,x,Subtype.ext ?_⟩
  change ASDGeometry.openEndMap (d := disk) side p =
    ASDGeometry.openEndMap (d := disk) side (sliceParameter side p.2 x)
  rfl

/-- Differentiate a cut column before choosing any coordinates.  The matrix
is read on the whole off-axis germ, while smoothness is needed only at q. -/
private theorem end_column_jet (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (a : P S) (χ : P S → ℝ) (D : P S → Matrix2)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := ASDGeometry.endPoint G side p hp
    (∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk)),
      let y := ASDGeometry.endPoint G side z hz
      ∀ w : E.Fiber y, modelAction (D y) (restrictedFrame E a y w) =
        ASDReference.endCoefficient E side y w) →
    χ =ᶠ[𝓝 q] (fun _ => 1) →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ D q →
    ∀ (j : Fin 2) (v : TangentSpace Completion.ambientEndModel p),
      let F := ASDReference.endSection E side (cutColumn E a χ j)
      let e := EuclideanSpace.basisFun (Fin 2) ℂ j
      let V := ASDGeometry.endVector G side p hp v
      F p = modelAction (D q) e ∧
        mvfderiv Completion.ambientEndModel F p v =
          modelAction (mvfderiv (𝓡 4) D q V) e := by
  intro G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q hread hχ hD j v F e V
  let I := Completion.ambientEndModel
  let K := endPointExt G side q
  let L : Matrix2 →L[ℝ] SU2Model := modelAction.flip e
  have hKp : K p = q := endPointExt_eq G side q p hp
  have hK : ContMDiffAt I (𝓡 4) ∞ K p := endPointExt_smooth G side q p hp
  have hone : ∀ᶠ z in 𝓝 p, χ (K z) = 1 := by
    have hχ' : χ =ᶠ[𝓝 (K p)] (fun _ => 1) := by
      rw [hKp]
      exact hχ
    exact hK.continuousAt.eventually hχ'
  have hGerm : F =ᶠ[𝓝 p] (fun z => L (D (K z))) := by
    filter_upwards [(endOffAxis_open G side).mem_nhds hp, hone] with z hz h1
    have hKz : K z = ASDGeometry.endPoint G side z hz := endPointExt_eq G side q z hz
    rw [hKz] at h1 ⊢
    let y := ASDGeometry.endPoint G side z hz
    have hF : F z = ASDReference.endCoefficient E side y (cutColumn E a χ j y) := by
      unfold F ASDReference.endSection
      rw [dite_eq_left hz]
    have hb : restrictedFrame E a y (cutColumn E a χ j y) = e := by
      change χ y = 1 at h1
      simp [cutColumn,h1,e]
    change F z = modelAction (D y) e
    rw [hF, ← hread z hz _, hb]
  have hDk : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Matrix2) D (K p) := by
    rw [hKp]
    exact hD.mdifferentiableAt (by simp)
  have hK' := hK.mdifferentiableAt (by simp)
  have hKV : mfderiv I (𝓡 4) K p v = V := endPointExt_derivative G side q p hp v
  have hKL := clm_mvfderiv_comp I L (hDk.comp p hK')
  have hKD := DFunLike.congr_fun hKL v
  change mvfderiv I (fun z => L (D (K z))) p v =
    L (mvfderiv I (D ∘ K) p v) at hKD
  rw [mvfderiv_comp_apply p hDk hK' v, hKV, hKp] at hKD
  constructor
  · change F p = L (D q)
    exact hGerm.self_of_nhds.trans (congrArg L (congrArg D hKp))
  · rw [mvfderiv_eq_of_eventuallyEq I hGerm]
    exact hKD

/-- The reference equation applies to the whole vector.  Only the boundary
term takes its spatial projection.  The adjoint increment retains V itself. -/
private theorem core_row (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (hG : S.GeometryConditions) (α : CobordismPerturbations.ConnectionCore S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (hA : A.val.val = CobordismPerturbations.coreConnection S α)
    (s : ASDConfiguration.Section S.bundle) (hs : ASDConfiguration.SmoothSection S.bundle s)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
    (ht : 1 < p.2.val) (v : TangentSpace Completion.ambientEndModel p) :
    let G := S.completion
    let E := S.bundle
    let q := ASDGeometry.endPoint G side p hp
    let V := ASDGeometry.endVector G side p hp v
    let B := (S.boundary side).val (ASDGeometry.endBoundaryPoint G side p hp)
      (ASDGeometry.endSpatialVector G side p hp v)
    let X := endMatrix E side p hp (α.val.val q ![V])
    let F := ASDReference.endSection E side s
    ASDReference.endCoefficient E side q (A.val.val s q V) =
      mvfderiv Completion.ambientEndModel F p v + modelAction (B + X) (F p) := by
  intro G E q V B X F
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have href : ASDReference.endCoefficient E side q (S.reference.val.val s q V) =
      mvfderiv Completion.ambientEndModel F p v + modelAction B (F p) :=
    hG.ends side s hs p ht hp v
  have hval : F p = ASDReference.endCoefficient E side q (s q) := by
    change ASDReference.endSection E side s p = _
    rw [ASDReference.endSection, dite_eq_left hp]
  have hinc : modelAction X (F p) =
      ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (α.val.val q ![V]) (s q)) := by
    rw [hval]
    exact endMatrix_action E side p hp _ (s q)
  have hsum : modelAction (B + X) (F p) = modelAction B (F p) + modelAction X (F p) := by
    rw [map_add, _root_.add_apply]
  rw [hA, coreConnection_apply, endUnitary_apply E side p hp, map_add,
    ← endUnitary_apply E side p hp, ← endUnitary_apply E side p hp,
    href, ← hinc, hsum, add_assoc]

/-- Read each matrix entry in the very columns defining the cut connection.
Left multiplication by D converts these columns to the prescribed end frame. -/
private theorem column_matrix_identity (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (a : P S) (χ : P S → ℝ)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) (q : P S)
    (D dD B : Matrix2) :
    let E := S.bundle
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ V : TangentSpace (𝓡 4) q,
    (∀ w : E.Fiber q, modelAction D (restrictedFrame E a q w) =
      ASDReference.endCoefficient E side q w) →
    (∀ j : Fin 2,
      let e := EuclideanSpace.basisFun (Fin 2) ℂ j
      ASDReference.endCoefficient E side q (A.val.val (cutColumn E a χ j) q V) =
        modelAction dD e + modelAction B (modelAction D e)) →
    D * cutColumnMatrix E a χ A q V = dD + B * D := by
  intro E
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro V hread hcol
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let T := cutColumnMatrix E a χ A q V
  ext i j
  let e := EuclideanSpace.basisFun (Fin 2) ℂ j
  let y := A.val.val (cutColumn E a χ j) q V
  have hleft : (D * T) i j = ASDReference.endCoefficient E side q y i := by
    rw [← hread y, action_eq_frameOp]
    rfl
  have hright : (modelAction dD e + modelAction B (modelAction D e)) i =
      (dD + B * D) i j := by
    have he : modelAction (dD + B * D) e =
        modelAction dD e + modelAction B (modelAction D e) := by
      rw [map_add, _root_.add_apply, modelAction_mul, ContinuousLinearMap.comp_apply]
    rw [← he, action_eq_frameOp]
    change op (dD + B * D) e i = _
    exact basis_entry _ i j
  exact hleft.trans ((congrArg (fun z : SU2Model => z i) (hcol j)).trans hright)

end Columns

/-- The same common physical coefficient on both sides of each cutoff reads
the complete perturbed core connection at every actual end point beyond time one. -/
theorem one_point_column_identifies_the_full_native_end_connection :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {p : P S | ∃ r : Completion.PositiveTime, ∃ x : Z, p = endSlice S.completion side r x}
    let cut := fun (a : P S) (χ : P S → ℝ) (p : P S) =>
      p ∈ complementFrameDomain E a ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) ∧
      χ =ᶠ[𝓝 p] (fun _ => 1)
    ∃ (D : P S → P S → Matrix2)
      (C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P S, TangentSpace (𝓡 4) p → Matrix2),
      (∀ p : P S, ∃ (a : P S) (χ : P S → ℝ), cut a χ p) ∧
      (∀ p ∈ U, ∀ a, D a p ∈ SU2 ∧
        (∀ w, op (D a p) (restrictedFrame E a p w) = ASDReference.endCoefficient E side p w) ∧
        (p ∈ complementFrameDomain E a → ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (D a) p)) ∧
      (∀ p ∈ U, ∀ a χ, cut a χ p →
        ∀ (A : ASDConfiguration.SmoothSU2Connection E) (v : TangentSpace (𝓡 4) p),
          C A p v = (D a p * cutColumnMatrix E a χ A p v -
            mvfderiv (𝓡 4) (D a) p v) * star (D a p)) ∧
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            endMatrix E side p hp (α.val.val q ![V]) := by
  intro Knot disk ν omega S side hG
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro E Z op U cut
  obtain ⟨D,C,hcut,hD,hC,_,_⟩ :=
    a_single_actual_connection_reading_on_both_sides_of_the_cutoff_gives_the_required_original_transport
      S side
  refine ⟨D,C,hcut,hD,hC,?_⟩
  intro α A hA p hp ht v q V
  let G := S.completion
  have hU : q ∈ U := point_in_slice G side p hp
  obtain ⟨a,χ,hq,hcols,hχ⟩ := hcut q
  have hread (y : P S) (hy : y ∈ U) (w : E.Fiber y) :
      modelAction (D a y) (restrictedFrame E a y w) = ASDReference.endCoefficient E side y w :=
    (action_eq_frameOp _ _).trans ((hD y hy a).2.1 w)
  have hjet := end_column_jet S side a χ (D a) p hp
    (fun z hz => hread _ (point_in_slice G side z hz)) hχ ((hD q hU a).2.2 hq)
  let B := (S.boundary side).val (ASDGeometry.endBoundaryPoint G side p hp)
    (ASDGeometry.endSpatialVector G side p hp v)
  let X := endMatrix E side p hp (α.val.val q ![V])
  let dD := mvfderiv (𝓡 4) (D a) q V
  have hmatrix : D a q * cutColumnMatrix E a χ A q V = dD + (B + X) * D a q := by
    apply column_matrix_identity S side a χ A q (D a q) dD (B + X) V (hread q hU)
    intro j e
    let s := cutColumn E a χ j
    let F := ASDReference.endSection E side s
    have hrow : ASDReference.endCoefficient E side q (A.val.val s q V) =
        mvfderiv Completion.ambientEndModel F p v + modelAction (B + X) (F p) :=
      core_row S side hG α A hA s (hcols j) p hp ht v
    have hval : F p = modelAction (D a q) e := (hjet j v).1
    have hder : mvfderiv Completion.ambientEndModel F p v =
        modelAction dD e := (hjet j v).2
    rw [hder, hval] at hrow
    exact hrow
  have hunit : D a q * star (D a q) = 1 :=
    Unitary.mul_star_self_of_mem (hD q hU a).1.1
  change C A q V = B + X
  rw [hC q hU a χ ⟨hq,hcols,hχ⟩ A V, hmatrix, add_sub_cancel_left,
    mul_assoc, hunit, mul_one]

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {p : P S | ∃ r : Completion.PositiveTime, ∃ x : Z, p = endSlice S.completion side r x}
    let cut := fun (a : P S) (χ : P S → ℝ) (p : P S) =>
      p ∈ complementFrameDomain E a ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) ∧
      χ =ᶠ[𝓝 p] (fun _ => 1)
    ∃ (D : P S → P S → Matrix2)
      (C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P S, TangentSpace (𝓡 4) p → Matrix2),
      (∀ p : P S, ∃ (a : P S) (χ : P S → ℝ), cut a χ p) ∧
      (∀ p ∈ U, ∀ a, D a p ∈ SU2 ∧
        (∀ w, op (D a p) (restrictedFrame E a p w) = ASDReference.endCoefficient E side p w) ∧
        (p ∈ complementFrameDomain E a → ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (D a) p)) ∧
      (∀ p ∈ U, ∀ a χ, cut a χ p →
        ∀ (A : ASDConfiguration.SmoothSU2Connection E) (v : TangentSpace (𝓡 4) p),
          C A p v = (D a p * cutColumnMatrix E a χ A p v -
            mvfderiv (𝓡 4) (D a) p v) * star (D a p)) ∧
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            endMatrix E side p hp (α.val.val q ![V]) := one_point_column_identifies_the_full_native_end_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePointColumnIdentifiesTheFullNativeEndConnection
