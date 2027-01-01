import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndColour
import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndSectionCoordinates
import KnotHolonomy.ContractRevision20261125.P003.BoundarySmoothSectionGerm
import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndSliceDerivative

/-!
Actual adjoint connection restriction on the original end. The reference and
native adjoint derivative are the Raw values. Every equation follows from
hS.ends and the defining native adjoint identity on genuine smooth sections.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryEndAdjointConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open ASDSectors ASDAdjoint BoundaryConnectionRestriction BoundaryEndColour
open BoundaryEndSectionCoordinates
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def matrixAction (M : Matrix2) (v : SU2Model) : SU2Model :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * v j)


def matrixActionCLM (M : Matrix2) : SU2Model →L[ℝ] SU2Model :=
  LinearMap.toContinuousLinearMap {
    toFun := matrixAction M
    map_add' := by
      intro v w
      apply PiLp.ext
      intro i
      simp [matrixAction, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r v
      apply PiLp.ext
      intro i
      simp [matrixAction]
      ring }

@[simp] theorem matrixActionCLM_apply (M : Matrix2) (v : SU2Model) :
    matrixActionCLM M v = matrixAction M v := rfl

def matrixActionBilinear : Matrix2 →L[ℝ] SU2Model →L[ℝ] SU2Model :=
  LinearMap.toContinuousLinearMap {
    toFun := matrixActionCLM
    map_add' := by
      intro M N
      ext v i
      simp [matrixActionCLM, matrixAction, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro r M
      ext v i
      simp [matrixActionCLM, matrixAction]
      ring }

@[simp] theorem matrixActionBilinear_apply (M : Matrix2) (v : SU2Model) :
    matrixActionBilinear M v = matrixAction M v := rfl


/-- The fixed real-linear left inverse of the literal Hilbert matrix inclusion. -/
def matrixRead : Matrix2 →L[ℝ] HilbertSU2 :=
  LinearMap.toContinuousLinearMap {
    toFun M := WithLp.toLp 2 ((M 0 0).im, M 0 1)
    map_add' := by intro M N; rfl
    map_smul' := by
      intro r M
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp }

@[simp] theorem matrixRead_toMatrix (a : HilbertSU2) : matrixRead (toMatrix a) = a := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [matrixRead, toMatrix_apply, coordinateMatrix]

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro a b h
  have h' := congrArg matrixRead h
  simpa only [matrixRead_toMatrix] using h'

def standardVector (j : Fin 2) : SU2Model := WithLp.toLp 2 (Pi.single j 1)

@[simp] theorem matrixAction_standardVector (M : Matrix2) (i j : Fin 2) :
    matrixAction M (standardVector j) i = M i j := by
  simp [matrixAction, standardVector, Pi.single_apply, Finset.sum_ite_eq']


theorem matrixAction_mul (M N : Matrix2) (a : SU2Model) :
    matrixAction (M * N) a = matrixAction M (matrixAction N a) := by
  apply PiLp.ext
  intro i
  simp [matrixAction, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem matrixAction_add (M N : Matrix2) (a : SU2Model) :
    matrixAction (M + N) a = matrixAction M a + matrixAction N a := by
  change matrixActionBilinear (M + N) a = _
  rw [map_add, add_apply]
  rfl

theorem matrixAction_sub (M N : Matrix2) (a : SU2Model) :
    matrixAction (M - N) a = matrixAction M a - matrixAction N a := by
  change matrixActionBilinear (M - N) a = _
  rw [map_sub, sub_apply]
  rfl

section Calculus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]


theorem mvfderiv_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} {p : M} (h : f =ᶠ[𝓝 p] g) :
    mvfderiv I f p = mvfderiv I g p := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

theorem matrixAction_mdifferentiableAt {f : M → Matrix2} {g : M → SU2Model} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, Matrix2) f p)
    (hg : MDifferentiableAt I 𝓘(ℝ, SU2Model) g p) :
    MDifferentiableAt I 𝓘(ℝ, SU2Model) (fun q => matrixAction (f q) (g q)) p := by
  exact (matrixActionBilinear.isBoundedBilinearMap.differentiableAt (f p,g p)).comp_mdifferentiableAt
    (f := fun q => (f q,g q)) (x := p) (hf.prodMk_space hg)

theorem matrixAction_mvfderiv [I.Boundaryless]
    {f : M → Matrix2} {g : M → SU2Model} {p : M} (v : TangentSpace I p)
    (hf : MDifferentiableAt I 𝓘(ℝ, Matrix2) f p)
    (hg : MDifferentiableAt I 𝓘(ℝ, SU2Model) g p) :
    mvfderiv I (fun q => matrixAction (f q) (g q)) p v =
      matrixAction (mvfderiv I f p v) (g p) + matrixAction (f p) (mvfderiv I g p v) := by
  rw [GaugeGeometry.mvfderiv_eq_chart_fderiv I (matrixAction_mdifferentiableAt I hf hg),
    GaugeGeometry.mvfderiv_eq_chart_fderiv I hf, GaugeGeometry.mvfderiv_eq_chart_fderiv I hg]
  have h := congrArg (fun D : V →L[ℝ] SU2Model => D v)
    (matrixActionBilinear.fderiv_of_bilinear
      (GaugeGeometry.differentiableAt_chart_of_mdifferentiableAt I hf)
      (GaugeGeometry.differentiableAt_chart_of_mdifferentiableAt I hg))
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, matrixActionBilinear_apply, extChartAt_to_inv, add_comm]
    at h
  convert h using 1

end Calculus

theorem endFrame_action_matrix (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (q : Complement (ASDGeometry.endKnot (K := K) side))
    (T : Fiber E (endSlice G side t q)) (v : E.Fiber (endSlice G side t q)) :
    endFrame E side t q (AdjointFiber.toEnd _ T v) =
      matrixAction (toMatrix (endColour E side t q T)) (endFrame E side t q v) := by
  let U := endFrame E side t q
  let T' := BoundaryAdjointConjugation.conjugation U T
  have hm : toMatrix (endColour E side t q T) = modelMatrix T' :=
    BoundaryAdjointModel.modelIdentification.property T'
  rw [hm]
  apply PiLp.ext
  intro i
  have h := BoundaryAtlasColourIsotropy.modelEnd_apply T' (U v) i
  change AdjointFiber.toEnd SU2Model (BoundaryAdjointConjugation.conjugation U T) (U v) i = _ at h
  rw [BoundaryAdjointConjugation.toEnd_conjugation] at h
  change U (AdjointFiber.toEnd _ T (U.symm (U v))) i = _ at h
  rw [U.symm_apply_apply] at h
  exact h

theorem smoothAdjointAction (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (T : ASDAdjoint.Section E) (s : OriginalSection E)
    (hT : ASDAdjoint.SmoothSection E J T) (hs : SmoothOriginalSection E s) :
    SmoothOriginalSection E (fun q => AdjointFiber.toEnd _ (T q) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have h := J.inclusion_smooth.comp hT
  exact h.clm_bundle_apply hs


/-- Actual adjoint coefficients in the original end framing, totalized only
outside the actual off-surface end. -/
def endAdjointCoefficient (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (T : ASDAdjoint.Section E) (p : UnitS3 × Completion.PositiveTime) : HilbertSU2 := by
  classical
  exact if hp : p ∈ endDomain G side then
    endColour E side p.2 (ASDGeometry.endBoundaryPoint G side p hp)
      (T (ASDGeometry.endPoint G side p hp)) else 0

theorem endAdjointCoefficient_endPosition (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (T : ASDAdjoint.Section E) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    endAdjointCoefficient E side T (endPosition side t q) =
      endColour E side t q (T (endSlice G side t q)) := by
  have hp : endPosition side t q ∈ endDomain G side := endPosition_not_surface G side t q
  rw [endAdjointCoefficient, dif_pos hp]
  rfl

theorem endSection_adjointAction (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (T : ASDAdjoint.Section E) (s : OriginalSection E) (p : UnitS3 × Completion.PositiveTime) :
    ASDReference.endSection E side (fun q => AdjointFiber.toEnd _ (T q) (s q)) p =
      matrixAction (toMatrix (endAdjointCoefficient E side T p))
        (ASDReference.endSection E side s p) := by
  classical
  by_cases hp : p ∈ endDomain G side
  · have hp' : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := hp
    simp only [ASDReference.endSection, endAdjointCoefficient, dif_pos hp, dif_pos hp']
    have h := endFrame_action_matrix E side p.2
      (ASDGeometry.endBoundaryPoint G side p hp) (T (ASDGeometry.endPoint G side p hp))
      (s (ASDGeometry.endPoint G side p hp))
    simp only [endFrame_apply] at h
    convert h using 1 <;> rfl
  · have hp' : ¬ (ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) := hp
    simp only [ASDReference.endSection, endAdjointCoefficient, dif_neg hp, dif_neg hp', map_zero]
    apply PiLp.ext
    intro i
    simp [matrixAction]

def endLocalConstant (E : FramedSU2Bundle.{u} d G) (side : Bool) (a : SU2Model) :
    OriginalSection E := fun q => (endTrivialization E side).symmL ℝ q a

theorem endLocalConstant_coefficient (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (a : SU2Model) (q : ASDGeometry.Complement G)
    (hq : q ∈ (endTrivialization E side).baseSet) :
    ASDReference.endCoefficient E side q (endLocalConstant E side a q) = a := by
  rw [← endTrivialization_apply]
  rw [← (endTrivialization E side).continuousLinearMapAt_apply_of_mem ℝ hq]
  exact (endTrivialization E side).continuousLinearMapAt_symmL hq a

theorem endLocalConstant_contMDiffOn (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (a : SU2Model) :
    letI := G.ambientCharts
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => (⟨q,endLocalConstant E side a q⟩ : TotalSpace SU2Model E.Fiber))
      (endTrivialization E side).baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalSmoothBundle E
  apply (endTrivialization E side).contMDiffOn_section_baseSet_iff.mpr
  apply contMDiffOn_const.congr
  intro q hq
  exact (endTrivialization_apply E side q _).trans (endLocalConstant_coefficient E side a q hq)

/-- Every constant vector in the literal end frame is realized on a whole
neighborhood by an actual global smooth original section. -/
theorem exists_smooth_endConstant (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) (a : SU2Model) :
    ∃ s : OriginalSection E, SmoothOriginalSection E s ∧
      ∀ᶠ r in 𝓝 p, ASDReference.endSection E side s r = a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  obtain ⟨s,hs,hgerm⟩ := BoundarySmoothSectionGerm.exists_smooth_germ E q
    (endLocalConstant E side a) (endTrivialization E side).baseSet
    (endTrivialization E side).open_baseSet (endTrivialization_endPoint_mem E side p hp)
    (endLocalConstant_contMDiffOn E side a)
  refine ⟨s,hs,?_⟩
  have hc : ContinuousAt (endPointLocal G side q) p :=
    (endPointLocal_contMDiffAt G side q p hp).continuousAt
  have he : endPointLocal G side q p = q := endPointLocal_eq G side q p hp
  have hg : ∀ᶠ r in 𝓝 p, s (endPointLocal G side q r) =
      endLocalConstant E side a (endPointLocal G side q r) := by
    have hqg : ∀ᶠ x in 𝓝 (endPointLocal G side q p), s x = endLocalConstant E side a x := by
      simpa only [he] using hgerm
    exact hc hqg
  filter_upwards [(endDomain_open G side).mem_nhds hp, hg] with r hr hs_r
  rw [endPointLocal_eq G side q r hr] at hs_r
  simp only [ASDReference.endSection,
    show ASDGeometry.openEndMap (d := d) side r ∉ range (Completion.surfaceMap d) from hr,
    dite_true, hs_r]
  exact endLocalConstant_coefficient E side a _ (endTrivialization_endPoint_mem E side r hr)


/-- Smoothness is read from genuine global test sections that agree locally
with the two literal original end-frame vectors. -/
theorem endAdjointMatrix_contMDiffAt (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (side : Bool) (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,Matrix2) ∞
      (fun r => toMatrix (endAdjointCoefficient E side T r)) p := by
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  obtain ⟨s,hs,hgerm⟩ := exists_smooth_endConstant E side p hp (standardVector j)
  have hTs := smoothAdjointAction E J T s hT hs
  have h := (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i : SU2Model →L[ℝ] ℂ).contDiff.comp_contMDiffAt
    (endSection_contMDiffAt E side _ hTs p hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [hgerm] with r hr
  change toMatrix (endAdjointCoefficient E side T r) i j =
    ASDReference.endSection E side (fun q => AdjointFiber.toEnd _ (T q) (s q)) r i
  rw [endSection_adjointAction, hr, matrixAction_standardVector]

theorem endAdjointCoefficient_contMDiffAt (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (side : Bool) (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,HilbertSU2) ∞
      (endAdjointCoefficient E side T) p := by
  have h := matrixRead.contDiff.comp_contMDiffAt (endAdjointMatrix_contMDiffAt E J side T hT p hp)
  simpa only [Function.comp_def, matrixRead_toMatrix] using h

/-- The defining native adjoint equation, after the literal original end
framing and both original end-reference equations. No test-value admission is
assumed here: the displayed section is any genuine smooth original section. -/
theorem actualEndAdjoint_onSection {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s) :
    endFrame S.bundle side t q
      (AdjointFiber.toEnd _
        (S.nativeAdjoint.val T (endSlice S.completion side t q)
          (ASDGeometry.endVector S.completion side (endPosition side t q)
            (endPosition_not_surface S.completion side t q) (endSpatialLift side t q v)))
        (s (endSlice S.completion side t q))) =
      mvfderiv Completion.ambientEndModel
        (ASDReference.endSection S.bundle side (fun r => AdjointFiber.toEnd _ (T r) (s r)))
        (endPosition side t q) (endSpatialLift side t q v) +
      matrixAction ((S.boundary side).val q v)
        (ASDReference.endSection S.bundle side (fun r => AdjointFiber.toEnd _ (T r) (s r))
          (endPosition side t q)) -
      matrixAction (toMatrix (endColour S.bundle side t q (T (endSlice S.completion side t q))))
        (mvfderiv Completion.ambientEndModel (ASDReference.endSection S.bundle side s)
          (endPosition side t q) (endSpatialLift side t q v) +
        matrixAction ((S.boundary side).val q v)
          (ASDReference.endSection S.bundle side s (endPosition side t q))) := by
  have hTs := smoothAdjointAction S.bundle S.adjoint T s hT hs
  rw [S.nativeAdjoint.property.2 T s hT hs, derivativeAction,
    (endFrame S.bundle side t q).map_sub, endFrame_action_matrix]
  rw [endFrame_apply, endFrame_apply]
  rw [actualEndSpatialConnection S hS side t ht q v _ hTs,
    actualEndSpatialConnection S hS side t ht q v s hs]
  rfl


/-- Original four-dimensional native adjoint derivative evaluated on the
actual spatial end tangent, then expressed in the original end colour frame. -/
def endAdjointDerivative {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d n omega)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q)
    (T : ASDAdjoint.Section S.bundle) : HilbertSU2 :=
  endColour S.bundle side t q
    (S.nativeAdjoint.val T (endSlice S.completion side t q)
      (ASDGeometry.endVector S.completion side (endPosition side t q)
        (endPosition_not_surface S.completion side t q) (endSpatialLift side t q v)))

/-- The entire actual end derivative matrix is dM + BM - MB. The proof tests
all original frame vectors through global smooth sections with fixed germs. -/
theorem actualEndAdjoint_matrix {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T) :
    toMatrix (endAdjointDerivative S side t q v T) =
      mvfderiv Completion.ambientEndModel
        (fun r => toMatrix (endAdjointCoefficient S.bundle side T r))
        (endPosition side t q) (endSpatialLift side t q v) +
      (S.boundary side).val q v * toMatrix (endColour S.bundle side t q (T (endSlice S.completion side t q))) -
      toMatrix (endColour S.bundle side t q (T (endSlice S.completion side t q))) * (S.boundary side).val q v := by
  let p := endPosition side t q
  let w := endSpatialLift side t q v
  let M := fun r => toMatrix (endAdjointCoefficient S.bundle side T r)
  let B := (S.boundary side).val q v
  have hp : p ∈ endDomain S.completion side := endPosition_not_surface S.completion side t q
  have hM : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,Matrix2) M p :=
    (endAdjointMatrix_contMDiffAt S.bundle S.adjoint side T hT p hp).mdifferentiableAt (by simp)
  have hpoint : M p = toMatrix (endColour S.bundle side t q (T (endSlice S.completion side t q))) := by
    dsimp only [M, p]
    rw [endAdjointCoefficient_endPosition]
  have haction : ∀ a : SU2Model,
      matrixAction (toMatrix (endAdjointDerivative S side t q v T)) a =
        matrixAction (mvfderiv Completion.ambientEndModel M p w + B * M p - M p * B) a := by
    intro a
    obtain ⟨s,hs,hgerm⟩ := exists_smooth_endConstant S.bundle side p hp a
    have hs0 : ASDReference.endSection S.bundle side s p = a := hgerm.self_of_nhds
    have hsframe : endFrame S.bundle side t q (s (endSlice S.completion side t q)) = a := by
      rw [endFrame_apply]
      have h := hs0
      simp only [p, ASDReference.endSection,
        dif_pos (endPosition_not_surface S.completion side t q)] at h
      exact h
    have hds : mvfderiv Completion.ambientEndModel (ASDReference.endSection S.bundle side s) p = 0 := by
      rw [mvfderiv_eventuallyEq Completion.ambientEndModel hgerm, mvfderiv_const]
    have hTs : ASDReference.endSection S.bundle side (fun r => AdjointFiber.toEnd _ (T r) (s r))
        =ᶠ[𝓝 p] (fun r => matrixAction (M r) a) := by
      filter_upwards [hgerm] with r hr
      rw [endSection_adjointAction, hr]
    have hdTs : mvfderiv Completion.ambientEndModel
        (ASDReference.endSection S.bundle side (fun r => AdjointFiber.toEnd _ (T r) (s r))) p w =
        matrixAction (mvfderiv Completion.ambientEndModel M p w) a := by
      rw [mvfderiv_eventuallyEq Completion.ambientEndModel hTs]
      have h := congrArg (fun D => D w)
        (GaugeGeometry.clm_mvfderiv_comp Completion.ambientEndModel (matrixActionBilinear.flip a) hM)
      exact h
    have h := actualEndAdjoint_onSection S hS side t ht q v T hT s hs
    rw [endFrame_action_matrix, hsframe, ← hpoint] at h
    change matrixAction (toMatrix (endAdjointDerivative S side t q v T)) a =
      mvfderiv Completion.ambientEndModel
        (ASDReference.endSection S.bundle side (fun r => AdjointFiber.toEnd _ (T r) (s r))) p w +
      matrixAction B (ASDReference.endSection S.bundle side
        (fun r => AdjointFiber.toEnd _ (T r) (s r)) p) -
      matrixAction (M p)
        (mvfderiv Completion.ambientEndModel (ASDReference.endSection S.bundle side s) p w +
          matrixAction B (ASDReference.endSection S.bundle side s p)) at h
    rw [hdTs, hds, zero_apply, zero_add, hs0, endSection_adjointAction, hs0] at h
    simpa only [matrixAction_sub, matrixAction_add, matrixAction_mul] using h
  ext i j
  have h := congrArg (fun z : SU2Model => z i) (haction (standardVector j))
  simp only [matrixAction_standardVector, hpoint] at h
  exact h


def boundaryAdjointSection (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (T : ASDAdjoint.Section E) :
    Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2 :=
  fun q => endColour E side t q (T (endSlice G side t q))

theorem boundaryAdjointSection_contMDiff (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    (side : Bool) (t : Completion.PositiveTime) (T : ASDAdjoint.Section E)
    (hT : ASDAdjoint.SmoothSection E J T) :
    ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (boundaryAdjointSection E side t T) := by
  intro q
  have h := (endAdjointCoefficient_contMDiffAt E J side T hT (endPosition side t q)
    (endPosition_not_surface G side t q)).comp q
    (BoundaryEndSliceDerivative.endPosition_contMDiff side t q)
  simp only [Function.comp_def, endAdjointCoefficient_endPosition] at h
  convert h using 1
  rfl

/-- The same derivative equality in the literal trace-Hilbert adjoint model. -/
theorem actualEndAdjoint_hilbert {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T) :
    endAdjointDerivative S side t q v T =
      mvfderiv Completion.ambientEndModel (endAdjointCoefficient S.bundle side T)
        (endPosition side t q) (endSpatialLift side t q v) +
      adjoint (GaugeGeometry.tangentFormToSU2 (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 q v) (boundaryAdjointSection S.bundle side t T q) := by
  have hσ := (endAdjointCoefficient_contMDiffAt S.bundle S.adjoint side T hT
    (endPosition side t q) (endPosition_not_surface S.completion side t q)).mdifferentiableAt (by simp)
  have hd := congrArg (fun D => D (endSpatialLift side t q v))
    (GaugeGeometry.clm_mvfderiv_comp Completion.ambientEndModel toMatrix hσ)
  apply toMatrix_injective
  rw [actualEndAdjoint_matrix S hS side t ht q v T hT, map_add, toMatrix_adjoint,
    GaugeGeometry.tangentFormToSU2_coe, hd]
  change toMatrix (mvfderiv Completion.ambientEndModel (endAdjointCoefficient S.bundle side T)
      (endPosition side t q) (endSpatialLift side t q v)) +
    (S.boundary side).val q v * toMatrix (boundaryAdjointSection S.bundle side t T q) -
    toMatrix (boundaryAdjointSection S.bundle side t T q) * (S.boundary side).val q v = _
  abel

/-- Exact restriction to the ORIGINAL boundary connection. This uses hS.ends,
S.nativeAdjoint's defining derivative identity, the actual end framing and the
actual spatial derivative. No normal-form or frame-alignment premise is added. -/
theorem actualEndAdjoint_boundaryConnection {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (v : TangentSpace (𝓡 3) q)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T) :
    endAdjointDerivative S side t q v T =
      GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 (boundaryAdjointSection S.bundle side t T) q v := by
  have hσ := (endAdjointCoefficient_contMDiffAt S.bundle S.adjoint side T hT
    (endPosition side t q) (endPosition_not_surface S.completion side t q)).mdifferentiableAt (by simp)
  have hd := BoundaryEndSliceDerivative.mvfderiv_endPosition side t q v
    (endAdjointCoefficient S.bundle side T) hσ
  have hfun : (fun r => endAdjointCoefficient S.bundle side T (endPosition side t r)) =
      boundaryAdjointSection S.bundle side t T := by
    funext r
    exact endAdjointCoefficient_endPosition S.bundle side T t r
  rw [hfun] at hd
  rw [GaugeGeometry.hilbertNativeAdjointConnection_apply, hd]
  exact actualEndAdjoint_hilbert S hS side t ht q v T hT

#print axioms actualEndAdjoint_boundaryConnection

end KnotHolonomy.ContractRevision20261125.P003.BoundaryEndAdjointConnection
