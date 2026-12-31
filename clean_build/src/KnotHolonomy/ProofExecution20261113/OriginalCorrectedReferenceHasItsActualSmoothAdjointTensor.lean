import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferencePreservesItsSameCartanGenerator
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsActualSmoothAdjointTensor

universe u

def ExpectedSameCorrectedReferenceCorrectionIsSmooth : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let adj := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := adj.fiberBundle
    letI := adj.vectorBundle
    letI := adj.smoothBundle
    let Aref := S.reference.val.val
    ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) →
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) →
      (∀ q v, (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref (fun p => P p (s p)) q v - P q (Aref s q v) = X q v (s q)) →
      ∃ a0 : ASDAdjoint.CovariantTensor E 1,
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (a0 q (fun _ => v)) =
          (P q).comp (X q v) - (X q v).comp (P q)) ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0


open ASDSectors
open scoped Bundle

open private originalFiberSmooth originalConnection_contMDiffOn_of_global
  frameSet frameSet_open frameSet_self actualFrame frameColumn frameColumn_smoothOn
  frameForward_smoothAt recoverAdjoint operatorFromColumns adjointCoordinates
  adjointCoordinates_recover transitionToFrame transitionInverse_apply transitionInverse_smoothAt
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

open private globalize_section_germ
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

set_option maxHeartbeats 1600000 in
/-- The exact same B2211 commutator correction is smooth in the supplied
actual adjoint bundle, including its tangent slots. -/
theorem the_same_corrected_reference_has_its_actual_smooth_adjoint_correction :
    ExpectedSameCorrectedReferenceCorrectionIsSmooth.{u} := by
  unfold ExpectedSameCorrectedReferenceCorrectionIsSmooth
  intro K disk nu omega S G E J Aref P X hProj hRank hNormal hP hReadX
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  obtain ⟨a0, hRead, _, _, _⟩ :=
    OriginalCorrectedReferencePreservesItsSameCartanGenerator.the_same_corrected_reference_connection_preserves_its_cartan_generator
      S P X hProj hRank hNormal hP hReadX
  refine ⟨a0, hRead, ?_⟩
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J a0).mpr
  intro U hU Y hY
  let M := ASDGeometry.Complement G
  let Z := Y 0
  let T : ASDAdjoint.Section E := fun x => a0 x (fun j => Y j x)
  let SmoothOn (W : Set M) (s : ASDAdjoint.OriginalSection E) : Prop :=
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) W
  have hApplyP (W : Set M) (hW : IsOpen W) (s : ASDAdjoint.OriginalSection E)
      (hs : SmoothOn W s) : SmoothOn W (fun x => P x (s x)) := by
    intro x hx
    obtain ⟨σ, hσ, hGerm⟩ := globalize_section_germ W hW s hs x hx
    have hPσ := hP σ hσ
    apply ContMDiffAt.contMDiffWithinAt
    apply (hPσ x).congr_of_eventuallyEq
    filter_upwards [hGerm] with y hy
    rw [hy]
  have hConnection (W : Set M) (hW : IsOpen W) (hWU : W ⊆ U)
      (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      SmoothOn W (fun x => Aref s x (Z x)) := by
    have hsOn : SmoothOn W s := hs.contMDiffOn
    have hA := originalConnection_contMDiffOn_of_global E Aref S.reference.val.property W hW
    have hAs := hA.contMDiff (σ := s) (by simpa using hsOn)
    intro x hx
    have hZ := (hY 0 x (hWU hx)).contMDiffAt (hU.mem_nhds (hWU hx))
    exact (((hAs x hx).contMDiffAt (hW.mem_nhds hx)).clm_bundle_apply hZ).contMDiffWithinAt
  have hApplyXGlobal (W : Set M) (hW : IsOpen W) (hWU : W ⊆ U)
      (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      SmoothOn W (fun x => X x (Z x) (s x)) := by
    have hFirst := hConnection W hW hWU (fun x => P x (s x)) (hP s hs)
    have hSecond := hApplyP W hW _ (hConnection W hW hWU s hs)
    have hSub := hFirst.sub_section hSecond
    have hEq : (fun x => Aref (fun p => P p (s p)) x (Z x) - P x (Aref s x (Z x))) =
        fun x => X x (Z x) (s x) := funext fun x => hReadX s hs x (Z x)
    change SmoothOn W _ at hSub
    rw [← hEq]
    exact hSub
  have hApplyX (W : Set M) (hW : IsOpen W) (hWU : W ⊆ U)
      (s : ASDAdjoint.OriginalSection E) (hs : SmoothOn W s) :
      SmoothOn W (fun x => X x (Z x) (s x)) := by
    intro x hx
    obtain ⟨σ, hσ, hGerm⟩ := globalize_section_germ W hW s hs x hx
    have hXσ := hApplyXGlobal W hW hWU σ hσ
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hXσ x hx).contMDiffAt (hW.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hGerm] with y hy
    rw [hy]
  have hValue (x : M) :
      ASDAdjoint.AdjointFiber.toEnd _ (T x) =
        (P x).comp (X x (Z x)) - (X x (Z x)).comp (P x) := by
    have hOne : (fun j : Fin 1 => Y j x) = fun _ => Z x := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (a0 x (fun j => Y j x)) = _
    rw [hOne]
    exact hRead x (Z x)
  have hApplyT (W : Set M) (hW : IsOpen W) (hWU : W ⊆ U)
      (s : ASDAdjoint.OriginalSection E) (hs : SmoothOn W s) :
      SmoothOn W (fun x => ASDAdjoint.AdjointFiber.toEnd _ (T x) (s x)) := by
    have hFirst := hApplyP W hW _ (hApplyX W hW hWU s hs)
    have hSecond := hApplyX W hW hWU _ (hApplyP W hW s hs)
    have hSub := hFirst.sub_section hSecond
    have hEq : (fun x => ASDAdjoint.AdjointFiber.toEnd _ (T x) (s x)) =
        fun x => P x (X x (Z x) (s x)) - X x (Z x) (P x (s x)) := by
      funext x
      rw [hValue x]
      rfl
    rw [hEq]
    exact hSub
  intro q hq
  let W := U ∩ frameSet E q
  have hW : IsOpen W := hU.inter (frameSet_open E q)
  have hqW : q ∈ W := ⟨hq, frameSet_self E q⟩
  have hColumns : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → SU2Model) ∞
      (fun x i => actualFrame E q x
        (ASDAdjoint.AdjointFiber.toEnd _ (T x) (frameColumn E q i x))) q := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hColumn : SmoothOn W (frameColumn E q i) :=
      (frameColumn_smoothOn E q i).mono inter_subset_right
    have hAction := hApplyT W hW inter_subset_left (frameColumn E q i) hColumn
    exact frameForward_smoothAt E q q (frameSet_self E q) _ ∞ le_rfl
      ((hAction q hqW).contMDiffAt (hW.mem_nhds hqW))
  have hCoordinates : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (fun x => adjointCoordinates E q x (T x)) q := by
    have hModel := recoverAdjoint.contMDiff.contMDiffAt.comp q
      (operatorFromColumns.contMDiff.contMDiffAt.comp q hColumns)
    exact hModel.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => (adjointCoordinates_recover E q x T).symm)
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hqe : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q
  apply ContMDiffAt.contMDiffWithinAt
  apply (e.contMDiffAt_section_iff (IB := 𝓡 4) hqe).mpr
  have hInverse := transitionInverse_smoothAt E J q q q (frameSet_self E q) hqe
  apply (hInverse.clm_apply hCoordinates).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hqe] with x hx
  change (e ⟨x, T x⟩).2 = (transitionToFrame E J q q x).inverse (adjointCoordinates E q x (T x))
  rw [transitionInverse_apply E J q q x hx, (adjointCoordinates E q x).symm_apply_apply]
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hx (T x)).symm


end KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsActualSmoothAdjointTensor
