import KnotHolonomy.ProofExecution20261113.AdjointConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryAdjointAndScalarGermReadsTheTruePhysicalPullbackAndAllRealDirections

universe u

theorem the_actual_ordinary_connection_coefficient_gives_the_full_scalar_and_adjoint_pullback_rule_in_true_tangent_vectors :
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
    ∀ (a : P) (z : X) (r : Fin 4 → V),
      let χ := extChartAt (𝓡 4) a
      let p := χ.symm z
      let v := (trivializationAt X (TangentSpace (𝓡 4) (M := P)) a).symmL ℝ p
      let Tr := trivializationAt V (ASDAdjoint.Fiber E) a
      let obs := fun (σ : ASDAdjoint.Section E) (y : X) =>
        Tr.continuousLinearMapAt ℝ (χ.symm y) (σ (χ.symm y))
      z ∈ AdjointTensorChartReadout.chartDomain E J a →
      (∀ j (o l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r j) (b l)) o =
          CovariantWeakSobolev.connectionCoefficient V D.val b a j o l z) →
      (∀ c : P → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c →
        ContDiffAt ℝ ∞ (c ∘ χ.symm) z ∧
        ∀ w : X, fderiv ℝ (c ∘ χ.symm) z w = mvfderiv (𝓡 4) c p (v w)) ∧
      ∀ σ, ASDAdjoint.SmoothSection E J σ →
        ContDiffAt ℝ ∞ (obs σ) z ∧
        ∀ w : X, fderiv ℝ (obs σ) z w + bracket (∑ j : Fin 4, w.ofLp j • r j) (obs σ z) =
          Tr.continuousLinearMapAt ℝ p (D.val σ p (v w)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P D X V b a z r χ p v Tr obs hz hr
  have ht : z ∈ χ.target := hz.1
  have hp : p ∈ Tr.baseSet := hz.2
  have hinv : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ χ.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z ht).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht)
  have hv (w : X) : v w = mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) := by
    have hs : p ∈ χ.source := χ.map_target ht
    have h : (v : Model 4 →L[ℝ] Model 4) =
        (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) χ.symm (range (𝓡 4)) (χ p) :
          Model 4 →L[ℝ] Model 4) :=
      TangentBundle.symmL_trivializationAt (I := 𝓡 4) (x₀ := a) (x := p)
        (by simpa [χ] using hs)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      show χ p = z from χ.right_inv ht] at h
    exact DFunLike.congr_fun h w
  constructor
  · intro c hc
    refine ⟨contMDiffAt_iff_contDiffAt.mp ((hc p).comp z hinv), ?_⟩
    intro w
    rw [hv]
    have h := mvfderiv_comp_apply z ((hc p).mdifferentiableAt (by simp))
      (hinv.mdifferentiableAt (by simp)) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
    rw [mvfderiv_eq_fderiv] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    exact h
  intro σ hσ
  have hsmooth : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, V)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace V (ASDAdjoint.Fiber E))) p := hσ p
  have hread : ContMDiffAt (𝓡 4) 𝓘(ℝ,V) ∞
      (fun y => Tr.continuousLinearMapAt ℝ y (σ y)) p := by
    apply ((Tr.contMDiffAt_section_iff (s := σ) hp).mp hsmooth).congr_of_eventuallyEq
    filter_upwards [Tr.open_baseSet.mem_nhds hp] with y hy
    exact Tr.continuousLinearMapAt_apply_of_mem ℝ hy _
  have hobs : ContDiffAt ℝ ∞ (obs σ) z := contMDiffAt_iff_contDiffAt.mp (hread.comp z hinv)
  refine ⟨hobs, ?_⟩
  intro w
  let I₀ := Fin ASDDomains.coefficientDimension
  let f : I₀ → P → ℝ := fun j y => Tr.localFrameCoeff (𝓡 4) b j y (σ y)
  let s : I₀ → ASDAdjoint.Section E := fun j => CovariantWeakSobolev.frameSection V b a j
  have hframe (j : I₀) (y : P) (hy : y ∈ Tr.baseSet) :
      s j y = Tr.localFrame b j y := by
    simp only [s, CovariantWeakSobolev.frameSection,
      Trivialization.localFrame_apply_of_mem_baseSet _ _ hy, Trivialization.basisAt,
      Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]
    rfl
  have hdiff := hsmooth.mdifferentiableAt (by simp)
  have hf (j : I₀) : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f j) p :=
    mdifferentiableAt_localFrameCoeff b hp hdiff j
  have hs (j : I₀) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, V))
      (fun y => (⟨y, s j y⟩ : TotalSpace V (ASDAdjoint.Fiber E))) p := by
    have hh : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, V)) ∞
        (fun y => (⟨y, s j y⟩ : TotalSpace V (ASDAdjoint.Fiber E))) Tr.baseSet := by
      apply (Tr.contMDiffOn_localFrame_baseSet ∞ b j).congr
      intro y hy
      rw [hframe j y hy]
    exact (hh.contMDiffAt (Tr.open_baseSet.mem_nhds hp)).mdifferentiableAt (by simp)
  have hterm (j : I₀) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, V))
      (fun y => (⟨y, (f j • s j) y⟩ : TotalSpace V (ASDAdjoint.Fiber E))) p :=
    (hf j).smul_section (hs j)
  have hsumdiff (t : Finset I₀) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, V))
      (fun y => (⟨y, (∑ j ∈ t, f j • s j) y⟩ : TotalSpace V (ASDAdjoint.Fiber E))) p := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := t) (fun j _ => hterm j))
  have hsum (t : Finset I₀) :
      D.val (∑ j ∈ t, f j • s j) p = ∑ j ∈ t, D.val (f j • s j) p := by
    induction t using Finset.induction_on with
    | empty => simp [D.val.isCovariantDerivativeOnUniv.zero]
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        D.val.isCovariantDerivativeOnUniv.add (hterm j) (hsumdiff t), ih]
  have heq : D.val σ p = D.val (∑ j : I₀, f j • s j) p := by
    apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdiff (hsumdiff _) Filter.univ_mem
    filter_upwards [Tr.open_baseSet.mem_nhds hp,
      Tr.eventually_eq_localFrame_sum_coeff_smul (I := 𝓡 4) b (s := σ) hp] with y hy he
    rw [Finset.sum_apply]
    refine he.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change f j y • Tr.localFrame b j y = f j y • s j y
    rw [hframe j y hy]
  have hcoeff (j : I₀) (y : P) (hy : y ∈ Tr.baseSet) :
      f j y = b.repr (Tr.continuousLinearMapAt ℝ y (σ y)) j := by
    rw [Tr.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact Tr.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := σ) hy
  have hdf (j : I₀) : mvfderiv (𝓡 4) (f j) p (v w) =
      b.repr (fderiv ℝ (obs σ) z w) j := by
    rw [hv]
    have h := mvfderiv_comp_apply z (hf j) (hinv.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
    rw [mvfderiv_eq_fderiv] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    let L : V →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
    have he : f j ∘ χ.symm =ᶠ[𝓝 z] L ∘ obs σ := by
      filter_upwards [hinv.continuousAt.preimage_mem_nhds (Tr.open_baseSet.mem_nhds hp)]
        with y hy
      exact hcoeff j (χ.symm y) hy
    have hd : fderiv ℝ (f j ∘ χ.symm) z = L.comp (fderiv ℝ (obs σ) z) := by
      rw [he.fderiv_eq]
      exact (L.hasFDerivAt.comp z (hobs.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (f j ∘ χ.symm) z w = _ at h
    exact h.symm.trans (DFunLike.congr_fun hd w)
  let R := ∑ i : Fin 4, w.ofLp i • r i
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hbr (j : I₀) (i : Fin 4) :
      Tr.continuousLinearMapAt ℝ p (D.val (s j) p (v (e i))) = bracket (r i) (b j) := by
    rw [hv, Tr.continuousLinearMapAt_apply_of_mem ℝ hp]
    apply b.repr.injective
    apply Finsupp.ext
    intro o
    exact (hr i o j).symm
  have hall (j : I₀) :
      Tr.continuousLinearMapAt ℝ p (D.val (s j) p (v w)) = bracket R (b j) := by
    have hw : (∑ i : Fin 4, w.ofLp i • e i) = w := e.sum_repr w
    conv =>
      lhs
      rw [← hw]
    simp only [R, map_sum, map_smul, sum_apply,
      smul_apply, hbr]
  have hsval (j : I₀) : Tr.continuousLinearMapAt ℝ p (s j p) = b j := by
    have h := Tr.continuousLinearMapAt_symmL (R := ℝ) hp (b j)
    rw [Tr.symmL_apply hp] at h
    exact h
  have hreadsum : (∑ j : I₀, f j p • b j) = obs σ z := by
    have hfval (j : I₀) : f j p = b.repr (obs σ z) j := hcoeff j p hp
    simp only [hfval]
    exact b.sum_repr _
  have hbrsum : (∑ j : I₀, f j p • bracket R (b j)) = bracket R (obs σ z) := by
    simpa only [map_sum, map_smul] using congrArg (bracket R) hreadsum
  symm
  calc
    _ = ∑ j : I₀, (f j p • bracket R (b j) +
        b.repr (fderiv ℝ (obs σ) z w) j • b j) := by
      rw [heq, hsum]
      simp only [sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [D.val.isCovariantDerivativeOnUniv.leibniz (hs j) (hf j)]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, hsval, hall, hdf]
    _ = _ := by
      rw [Finset.sum_add_distrib, hbrsum, b.sum_repr, add_comm]

end KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryAdjointAndScalarGermReadsTheTruePhysicalPullbackAndAllRealDirections
