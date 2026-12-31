import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothEndDerivativeHasTheActualMatrixLawInAllOrdinaryAndLiftedActingFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1050000000
set_option maxRecDepth 113000
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalEverySmoothEndDerivativeHasTheActualMatrixLawInAllOrdinaryAndLiftedActingFrames
open EndHigherCovariantJets
open OriginalASDDataToCoulombQuotient (original_complement_uniformizing_map_smooth_local_inverse)
open private ordinaryChart actual_cover_chart_smooth assemble_ordinary_chart from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
set_option maxHeartbeats 1710000000
set_option maxRecDepth 174000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRegularPointOfBothTrueLiftsHasOneSmoothBranchReadingAllActualEndSections

universe u

theorem a_single_centered_inverse_reads_every_genuine_smooth_tensor_in_all_the_acting_frames_on_either_lift :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let D := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let Tan := fun p : P => TangentSpace (𝓡 4) p
    let Via := fun (i : I) (y w : X) (R : ∀ p : P, Tan p → Prop) => Sum.elim
      (fun a : P => R ((χ a).symm y)
        ((trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ ((χ a).symm y) w))
      (fun s => ∀ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
        R (ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩)
          (ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ w)) i
    let F₀ := ASDWeightedGauge.EndModel
    let T₀ := CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 0
    0 < ν →
    ∀ (i : I) (W : Set X) (r : Fin 4 → X → V),
      W ⊆ valid i →
      Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r j z) (b l)) o =
          CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z)
        (fun s => ∃ B : X → X →L[ℝ] V →L[ℝ] V,
          ASDAdjoint.CoverConnectionCondition E (C s) J S.reference.val.val D B ∧
          ∀ j z, z ∈ W → bracket (r j z) = B z (e j)) i →
      ∀ (c : X) (L : X ≃L[ℝ] X) (U : Set X),
        let α := fun z => c + L z
        let Reg := fun y : X => Sum.elim (fun _ : P => True)
          (fun s => y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
        IsOpen U → α '' U ⊆ W → (∀ z ∈ U, Reg (α z)) →
        ∀ x ∈ U, ∃ (p : P) (O : Set X) (φ ψ : X → X),
          let q := fun z => (χ p).symm (χ p p + φ z)
          IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ φ x = 0 ∧ ContDiffOn ℝ ∞ φ O ∧
          (∀ z ∈ O, ContDiffAt ℝ ∞ ψ (φ z) ∧ ψ (φ z) = z ∧
            ∀ᶠ y in 𝓝 (φ z), φ (ψ y) = y) ∧
          (∀ z ∈ O, Via i (α z) 0 fun a _ => a = q z) ∧
          (∀ z ∈ O, ∃ A, Frame i (α z) (q z) A) ∧
          ∀ a : T₀, CovariantSobolev.SmoothTensor F₀ a →
            ∃ Y : X → Matrix2, ContDiffOn ℝ ∞ Y O ∧
              ∀ z ∈ O, ∀ A, Frame i (α z) (q z) A → ∀ v,
                op (Y z) (A v) = A (ASDAdjoint.FrobeniusEnd.toEnd _
                  (a (q z) Fin.elim0) v) := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P D X V b H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro I C χ valid e op Tr obs Frame Tan Via F₀ T₀ hν i W r hW hr c L U α Reg hU hα hreg x hx
  let Regular := fun (k : I) (y : X) => Sum.elim (fun _ : P => True)
    (fun s => y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) k
  have hw : ∀ z ∈ U, α z ∈ W := fun z hz => hα ⟨z,hz,rfl⟩
  have localBranch : ∀ (k : I) (t : X), t ∈ valid k → Regular k t →
      ∃ (f : OpenPartialHomeomorph X P) (N : Set X), IsOpen N ∧ t ∈ N ∧ t ∈ f.source ∧
        (∀ z ∈ f.source ∩ N, ContMDiffAt 𝓘(ℝ,X) (𝓡 4) ∞ f z ∧
          ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ f.symm (f z)) ∧
        (∀ z ∈ f.source ∩ N, Via k z 0 fun p _ => p = f z) := by
    intro k t ht hrt
    cases k with
    | inl a =>
      change t ∈ AdjointTensorChartReadout.chartDomain E J a at ht
      refine ⟨(ordinaryChart a).symm, univ, isOpen_univ, mem_univ _, ht.1, ?_, ?_⟩
      · intro z hz
        have hz' : z ∈ (χ a).target := hz.1
        have hq : (χ a).symm z ∈ (χ a).source := (χ a).map_target hz'
        refine ⟨(contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz').contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz'), ?_⟩
        change ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ (χ a) ((χ a).symm z)
        refine contMDiffAt_extChartAt' (I := 𝓡 4) (x := a) ?_
        rw [← extChartAt_source (𝓡 4) a]
        exact hq
      · intro z hz
        exact Eq.refl ((χ a).symm z)
    | inr s =>
      let w : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := ⟨t,hrt⟩
      obtain ⟨f,hf,hval,_,_⟩ :=
        original_complement_uniformizing_map_smooth_local_inverse G hν.ne' (C s).chart w
      refine ⟨f,_,(C s).offAxis_open,w.property,hf,
        actual_cover_chart_smooth G hν.ne' (C s).chart _ (C s).offAxis_open rfl f hval,?_⟩
      intro z hz h
      exact (hval ⟨z,h⟩ hz.1).symm
  obtain ⟨f,N,hN,hxN,hxf,hfs,hfv⟩ := localBranch i (α x) (hW (hw x hx)) (hreg x hx)
  let p := f (α x)
  obtain ⟨d,hxd,hsub,_,hd,hdi,hcoord⟩ :=
    assemble_ordinary_chart N hN (α x) hxN f hxf p rfl univ isOpen_univ (mem_univ _) hfs
  let O := U ∩ α ⁻¹' d.source
  let t := χ p p
  let φ := fun z => d (α z) - t
  let ψ := fun y => L.symm (d.symm (t + y) - c)
  let q := fun z => (χ p).symm (t + φ z)
  have ha : ContDiff ℝ ∞ α := contDiff_const.add L.contDiff
  have hdO : ∀ z ∈ O, α z ∈ d.source := fun _ hz => hz.2
  have hshift (z : X) : t + φ z = d (α z) := by
    dsimp only [φ]
    rw [add_comm, sub_add_cancel]
  have hVia : ∀ z ∈ O, Via i (α z) 0 fun a _ => a = q z := by
    intro z hz
    have hdz := hdO z hz
    obtain ⟨hs,he⟩ := hcoord (α z) hdz
    have hq : q z = f (α z) := by
      change (χ p).symm (t + φ z) = _
      rw [hshift, he]
      exact (χ p).left_inv hs
    rw [hq]
    exact hfv (α z) (hsub hdz)
  have useVia : ∀ (k : I) (y : X) (a : P), Regular k y →
      (Via k y 0 fun b _ => b = a) →
      ∀ R : ∀ b : P, Tan b → Prop, Via k y 0 R → ∃ v, R a v := by
    intro k y a hy he R hR
    cases k with
    | inl b =>
      change (χ b).symm y = a at he
      rw [← he]
      exact ⟨(trivializationAt X (TangentSpace (𝓡 4) (M := P)) b).symmL ℝ
        ((χ b).symm y) 0,hR⟩
    | inr s =>
      have h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := hy
      have heq : ASDAdjoint.coverPoint ν (C s).chart ⟨y,h⟩ = a := he h
      rw [← heq]
      exact ⟨ASDAdjoint.coverTangent ν (C s).chart ⟨y,h⟩ 0,hR h⟩
  have frames : ∀ (k : I) (y : X), y ∈ valid k →
      Via k y 0 fun a _ => ∃ A, Frame k y a A := by
    intro k y hy
    cases k with
    | inl b =>
      change y ∈ AdjointTensorChartReadout.chartDomain E J b at hy
      let a := (χ b).symm y
      have hb : a ∈ (Tr b).baseSet := hy.2
      let A := J.unitaryFrame b a hb
      change ∃ A, Frame (.inl b) y a A
      refine ⟨A,?_⟩
      intro γ v
      have hobs : obs (.inl b) γ y = (Tr b).continuousLinearEquivAt ℝ a hb (γ a) :=
        (Tr b).continuousLinearMapAt_apply_of_mem ℝ hb (γ a)
      rw [hobs]
      have hc : ASDAdjoint.AdjointFiber.toEnd SU2Model
          ((Tr b).continuousLinearEquivAt ℝ a hb (γ a)) =
          ASDAdjoint.conjugateInFrame E a A (γ a) := J.frame_conjugation b a hb (γ a)
      rw [hc]
      change A (ASDAdjoint.AdjointFiber.toEnd _ (γ a) (A.symm (A v))) = _
      rw [A.symm_apply_apply]
    | inr s =>
      intro h
      let w : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := ⟨y,h⟩
      let a := ASDAdjoint.coverPoint ν (C s).chart w
      let A := (C s).unitaryFrame w
      refine ⟨A,?_⟩
      intro γ v
      have hobs : obs (.inr s) γ y = (C s).fiberIsometry w (γ a) := by
        dsimp only [obs, Sum.elim]
        rw [dite_eq_left h]
      rw [hobs,(C s).frame_conjugation w (γ a)]
      change A (ASDAdjoint.AdjointFiber.toEnd _ (γ a) (A.symm (A v))) = _
      rw [A.symm_apply_apply]
  refine ⟨p,O,φ,ψ, hU.inter (d.open_source.preimage ha.continuous), ⟨hx,hxd⟩,
    inter_subset_left, ?_, ?_, ?_, hVia, ?_, ?_⟩
  · exact sub_eq_zero.mpr (hcoord _ hxd).2
  · exact (hd.comp ha.contDiffOn (fun z hz => hdO z hz)).sub contDiffOn_const
  · intro z hz
    have hdz := hdO z hz
    have ht : t + φ z ∈ d.target := by rw [hshift]; exact d.map_source hdz
    have hplus : ContDiff ℝ ∞ (fun y : X => t + y) := contDiff_const.add contDiff_id
    refine ⟨?_,?_,?_⟩
    · have hi := (hdi _ ht).contDiffAt (d.open_target.mem_nhds ht)
      exact L.symm.contDiff.contDiffAt.comp (φ z)
        ((hi.comp (φ z) hplus.contDiffAt).sub contDiffAt_const)
    · change L.symm (d.symm (t + φ z) - c) = z
      rw [hshift,d.left_inv hdz]
      change L.symm (c + L z - c) = z
      rw [add_sub_cancel_left,L.symm_apply_apply]
    · filter_upwards [hplus.continuous.continuousAt.preimage_mem_nhds
        (d.open_target.mem_nhds ht)] with y hy
      change t + y ∈ d.target at hy
      change d (c + L (L.symm (d.symm (t + y) - c))) - t = y
      rw [L.apply_symm_apply,add_comm c,sub_add_cancel,d.right_inv hy,add_sub_cancel_left]
  · intro z hz
    obtain ⟨_,h⟩ := useVia i (α z) (q z) (hreg z hz.1) (hVia z hz)
      (fun a _ => ∃ A, Frame i (α z) a A) (frames i (α z) (hW (hw z hz.1)))
    exact h
  · intro a ha₀
    let T : ASDWeightedGauge.EndSection E := fun p => a p Fin.elim0
    have hT : ASDWeightedGauge.SmoothEndSection E H T := by
      let Z : Fin 0 → ∀ p : P, Tan p := Fin.elim0
      have hs := (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations
        E H (p := 0) a).mp ha₀ univ isOpen_univ Z (fun j => Fin.elim0 j)
      have ht := contMDiffOn_univ.mp hs
      refine ht.congr ?_
      intro p
      exact congrArg (fun v => (⟨p,a p v⟩ : TotalSpace F₀ (ASDWeightedGauge.EndFiber E)))
        (show (Fin.elim0 : Fin 0 → Tan p) = (fun j => Z j p) from funext fun j => Fin.elim0 j)
    obtain ⟨Y,hY⟩ :=
      the_same_actual_native_end_section_reads_its_matrix_and_first_derivative_in_every_true_physical_direction
        S i W r hW hr T hT
    have hread : ∀ z ∈ O, ContDiffAt ℝ ∞ Y (α z) ∧
        ∀ A, Frame i (α z) (q z) A → ∀ v,
          op (Y (α z)) (A v) = A (ASDAdjoint.FrobeniusEnd.toEnd _ (T (q z)) v) := by
      intro z hz
      obtain ⟨v,hs,hval⟩ := useVia i (α z) (q z) (hreg z hz.1) (hVia z hz)
        (fun p v => ContDiffAt ℝ ∞ Y (α z) ∧
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F → ∀ x,
            op (Y (α z)) (F x) = F (ASDAdjoint.FrobeniusEnd.toEnd _ (T p) x) ∧
            let R := matrixRead (∑ j : Fin 4, (0 : X).ofLp j • r j (α z))
            op (fderiv ℝ Y (α z) (0 : X) + R * Y (α z) - Y (α z) * R) (F x) =
              F (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val T p v) x))
        (hY (α z) (hw z hz.1) 0)
      exact ⟨hs,fun A hA w => (hval A hA w).1⟩
    exact ⟨Y ∘ α, fun z hz => ((hread z hz).1.comp z ha.contDiffAt).contDiffWithinAt,
      fun z hz => (hread z hz).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryRegularPointOfBothTrueLiftsHasOneSmoothBranchReadingAllActualEndSections
