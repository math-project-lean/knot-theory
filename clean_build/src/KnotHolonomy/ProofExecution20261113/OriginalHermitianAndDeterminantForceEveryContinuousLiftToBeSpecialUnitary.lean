import KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private actual_normalized_frame_det from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
set_option synthInstance.maxHeartbeats 1200000
set_option maxRecDepth 47000
set_option maxHeartbeats 23000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

open private read_column hermitian_reading_is_unitary read_in_any_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom

namespace KnotHolonomy.ProofExecution20261113.OriginalHermitianAndDeterminantForceEveryContinuousLiftToBeSpecialUnitary

universe u

private theorem read_at_own_center
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (q : P S)
    (F : S.bundle.Fiber q ≃L[ℂ] S.bundle.Fiber q) :
    let E := S.bundle
    let R := restrictedFrame E q q
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ v w, E.Hermitian q (F v) (F w) = E.Hermitian q v w) →
    (∀ v w, E.Determinant q (F v) (F w) = E.Determinant q v w) →
    ∃ g : SU2, ∀ w, op g (R w) = R (F w) := by
  intro E R op hH hDet
  let T : SU2Model →L[ℂ] SU2Model :=
    (R.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (F.toContinuousLinearMap.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let M : Matrix2 := op.symm T
  have hop : op M = T := op.apply_symm_apply T
  have hT (z : SU2Model) : op M z = R (F (R.symm z)) := by
    rw [hop]
    rfl
  have hread (w : E.Fiber q) : op M (R w) = R (F w) := by
    rw [hT, R.symm_apply_apply]
  have hinner (x y : SU2Model) :
      inner ℂ (op M x) (op M y) = inner ℂ x y := by
    rw [hT, hT]
    calc
      _ = E.Hermitian q (F (R.symm x)) (F (R.symm y)) :=
        R.inner_map_map _ _
      _ = E.Hermitian q (R.symm x) (R.symm y) := hH _ _
      _ = inner ℂ x y := R.symm.inner_map_map _ _
  have hU : M ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    hermitian_reading_is_unitary M hinner
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hnorm (x y : SU2Model) :
      E.Determinant q (R.symm x) (R.symm y) = x 0 * y 1 - x 1 * y 0 :=
    actual_normalized_frame_det E q q x y
  have hpull (x : SU2Model) : R.symm (op M x) = F (R.symm x) := by
    rw [hT, R.symm_apply_apply]
  have hone : E.Determinant q (R.symm (e 0)) (R.symm (e 1)) = 1 := by
    rw [hnorm]
    simp [e, EuclideanSpace.basisFun_apply]
  have hcol (i j : Fin 2) : (op M (e j)) i = M i j :=
    read_column M i j
  have hdet : M.det = 1 := by
    calc
      M.det = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
        rw [Matrix.det_fin_two, mul_comm (M 0 1) (M 1 0)]
      _ = E.Determinant q (R.symm (op M (e 0))) (R.symm (op M (e 1))) := by
        rw [hnorm, hcol, hcol, hcol, hcol]
      _ = E.Determinant q (F (R.symm (e 0))) (F (R.symm (e 1))) := by
        rw [hpull, hpull]
      _ = E.Determinant q (R.symm (e 0)) (R.symm (e 1)) := hDet _ _
      _ = 1 := hone
  have hSU : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU, hdet⟩
  exact ⟨⟨M, hSU⟩, hread⟩

private theorem unique_action_in_frame
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (R F : W ≃ₗᵢ[ℂ] SU2Model) (g : W ≃L[ℂ] W) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∃ U : SU2, ∀ s, op U (R s) = R (g s)) →
    ∃! U : Matrix2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ s, op U (F s) = F (g s) := by
  intro op h
  obtain ⟨U, hU⟩ := h
  obtain ⟨Q, hQ, _⟩ :=
    (read_in_any_unitary_frame R F (fun _ s => g s) (fun _ => U)
      (fun _ => hU)).2.2.1
  refine ⟨(Q 0 : Matrix2), ⟨(Q 0).property, hQ 0⟩, ?_⟩
  intro A hA
  apply op.injective
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨s, rfl⟩ := F.surjective z
  exact (hA.2 s).trans (hQ 0 s).symm

private theorem action_and_inverse
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : W ≃ₗᵢ[ℂ] SU2Model) (g : W ≃L[ℂ] W) (A : Matrix2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∃! U : Matrix2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ s, op U (F s) = F (g s)) →
    (∀ s, op A (F s) = F (g s)) →
    A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ s, op (star A) (F s) = F (g.symm s) := by
  intro op hex hread
  obtain ⟨U, ⟨hU, hact⟩, _⟩ := hex
  have hAU : A = U := by
    apply op.injective
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨s, rfl⟩ := F.surjective z
    exact (hread s).trans (hact s).symm
  have ha : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := hAU.symm ▸ hU
  have hunit := (Matrix.mem_specialUnitaryGroup_iff.mp ha).1
  have hleft : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hunit
  refine ⟨ha, ?_⟩
  intro s
  have hs : op A (F (g.symm s)) = F s := by
    rw [hread, g.apply_symm_apply]
  calc
    op (star A) (F s) = op (star A) (op A (F (g.symm s))) :=
      congrArg (op (star A)) hs.symm
    _ = op (star A * A) (F (g.symm s)) := by
      rw [map_mul]
      rfl
    _ = F (g.symm s) := by
      rw [hleft, map_one]
      rfl

private theorem extend_matrix_identities
    (O : Set (Model 4)) (hO : IsOpen O) (Y : Model 4 → Matrix2)
    (hY : ContinuousOn Y O)
    (hae : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hid : Continuous (fun A : Matrix2 => A) := continuous_id
  have hu : Continuous (fun A : Matrix2 => Aᴴ * A) :=
    hid.matrix_conjTranspose.matrix_mul hid
  have hd : Continuous (fun A : Matrix2 => A.det) := hid.matrix_det
  have hgram : (fun z => (Y z)ᴴ * Y z) =ᵐ[(volume : Measure (Model 4)).restrict O]
      (fun _ => (1 : Matrix2)) := by
    filter_upwards [hae] with z hz
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hz).1
  have hdet : (fun z => (Y z).det) =ᵐ[(volume : Measure (Model 4)).restrict O]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [hae] with z hz
    exact (Matrix.mem_specialUnitaryGroup_iff.mp hz).2
  intro z hz
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose]
    exact Measure.eqOn_open_of_ae_eq hgram hO (hu.comp_continuousOn hY)
      continuousOn_const hz
  · exact Measure.eqOn_open_of_ae_eq hdet hO (hd.comp_continuousOn hY)
      continuousOn_const hz

theorem hermitian_and_determinant_force_every_continuous_lift_to_be_special_unitary :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
    (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) →
    (∀ n p, ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
      ∃! U : Matrix2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ s, op U (F s) = F (g n p s)) ∧
    ∀ O : Set (Model 4), IsOpen O →
      ∀ (i : ℕ) (Y : Model 4 → Matrix2),
      (∀ z ∈ O, ContDiffAt ℝ 1 Y z) →
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, ∀ s, op (Y z) (F s) = F (g i p s)) →
      (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          ∀ s, op (star (Y z)) (F s) = F ((g i p).symm s)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E P op g hH hD
  have hframe (n : ℕ) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) :
      ∃! U : Matrix2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ s, op U (F s) = F (g n p s) :=
    unique_action_in_frame (restrictedFrame E p p) F (g n p)
      (read_at_own_center S p (g n p) (hH n p) (hD n p))
  refine ⟨hframe, ?_⟩
  intro O hO i Y hY hae
  have hboth : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
        ∀ s, op (star (Y z)) (F s) = F ((g i p).symm s) := by
    filter_upwards [hae] with z hz
    obtain ⟨p, F, hread⟩ := hz
    obtain ⟨hu, hinv⟩ := action_and_inverse F (g i p) (Y z) (hframe i p F) hread
    exact ⟨hu, p, F, hinv⟩
  have hc : ContinuousOn Y O := fun z hz => (hY z hz).continuousAt.continuousWithinAt
  exact ⟨extend_matrix_identities O hO Y hc (hboth.mono fun _ hz => hz.1),
    hboth.mono fun _ hz => hz.2⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
    (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) →
    (∀ n p, ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
      ∃! U : Matrix2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∀ s, op U (F s) = F (g n p s)) ∧
    ∀ O : Set (Model 4), IsOpen O →
      ∀ (i : ℕ) (Y : Model 4 → Matrix2),
      (∀ z ∈ O, ContDiffAt ℝ 1 Y z) →
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, ∀ s, op (Y z) (F s) = F (g i p s)) →
      (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          ∀ s, op (star (Y z)) (F s) = F ((g i p).symm s)) := hermitian_and_determinant_force_every_continuous_lift_to_be_special_unitary.{u}

end KnotHolonomy.ProofExecution20261113.OriginalHermitianAndDeterminantForceEveryContinuousLiftToBeSpecialUnitary
