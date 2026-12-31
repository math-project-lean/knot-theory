import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegularWeakAdjointJetsHaveTheirActualOrbifoldCore
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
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
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient

universe u

open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalASDPhysicalSmallGaugeAndCoulombSlice
open private adjoint_nativeConnection_localFrame_formula
  adjoint_nativeConnection_frameSection_eq_localFrame adjoint_frameSection_contMDiffOn from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads

theorem the_actual_native_ordinary_connection_has_its_same_smooth_coordinate_coefficient :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let read := fun (Y : ASDAdjoint.Section E) (z : Model 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z))
      ∃ B : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V,
        ContDiffOn ℝ ∞ B U ∧
        (∀ z ∈ U, ∀ (i : Fin 4) (k l : Fin ASDDomains.coefficientDimension),
          ASDDomains.coefficientBasis.repr
            (B z (S4StereographicMetric.basis i) (ASDDomains.coefficientBasis l)) k =
            CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val
              ASDDomains.coefficientBasis a i k l z) ∧
        (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          ContDiffOn ℝ ∞ (read Y) U ∧
          ∀ z ∈ U, ∀ v : Model 4,
            fderiv ℝ (read Y) z v + B z v (read Y z) =
              T.continuousLinearMapAt ℝ (χ.symm z) (S.nativeAdjoint.val Y (χ.symm z)
                (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) χ.symm z v))) := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro a χ T U read
  let P := ASDGeometry.Complement G
  let W := ASDAdjoint.Fiber E
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let O : Set P := χ.source ∩ T.baseSet
  have ho : IsOpen O := (isOpen_extChartAt_source (I := 𝓡 4) a).inter T.open_baseSet
  have hu : IsOpen U := (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) T.open_baseSet
  have hinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ χ.symm U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).mono (fun _ hz => hz.1)
  let coord (k : Fin r) : V →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
  have hc (Y : ASDAdjoint.Section E) (z : Model 4) (hz : z ∈ U) (k : Fin r) :
      T.localFrameCoeff (𝓡 4) b k (χ.symm z) (Y (χ.symm z)) = coord k (read Y z) := by
    rw [T.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := Y) hz.2]
    change _ = b.repr (T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z))) k
    rw [T.continuousLinearMapAt_apply_of_mem ℝ hz.2]
  have hs (Y : ASDAdjoint.Section E)
      (hY : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, V)) ∞
        (fun x => (⟨x, Y x⟩ : TotalSpace V W)) O) :
      ContDiffOn ℝ ∞ (read Y) U := by
    have hk (k : Fin r) : ContDiffOn ℝ ∞ (fun z => coord k (read Y z)) U := by
      have h := contMDiffOn_localFrameCoeff (e := T) b ho (fun _ hx => hx.2) hY k
      apply (h.comp hinv (fun _ hz => ⟨χ.map_target hz.1, hz.2⟩)).contDiffOn.congr
      exact fun z hz => (hc Y z hz k).symm
    have he : read Y = fun z => ∑ k : Fin r, coord k (read Y z) • b k :=
      funext fun z => (b.sum_repr (read Y z)).symm
    exact he.symm ▸ (show ContDiffOn ℝ ∞ (fun z => ∑ k : Fin r, coord k (read Y z) • b k) U
      from ContDiffOn.sum fun k _ => (hk k).smul contDiffOn_const)
  let F (l : Fin r) : ASDAdjoint.Section E := CovariantWeakSobolev.frameSection V b a l
  let δ (z : Model 4) : Model 4 →L[ℝ] TangentSpace (𝓡 4) (χ.symm z) :=
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) χ.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
  let R (l : Fin r) (z : Model 4) : Model 4 →L[ℝ] V :=
    (T.continuousLinearMapAt ℝ (χ.symm z)).comp ((D.val (F l) (χ.symm z)).comp (δ z))
  have hδ (v z : Model 4) (hz : z ∈ U) :
      nativeChartCoordinateField (𝓡 4) a v (χ.symm z) = δ z v :=
    nativeChartCoordinateField_inverseChart (𝓡 4) a v hz.1
  have hR (l : Fin r) (v : Model 4) : ContDiffOn ℝ ∞ (fun z => R l z v) U := by
    let X := nativeChartCoordinateField (𝓡 4) a v
    have hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) P)) O :=
      fun x hx => (LeviCivitaSmooth.coordinateField_smoothAt a v hx.1).contMDiffWithinAt
    have hframe := (adjoint_frameSection_contMDiffOn E J a b l).mono (fun _ (hx : _ ∈ O) => hx.2)
    have hD := AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A D O ho
    have hcov := hD.contMDiff (σ := F l) (by simpa [F] using hframe)
    apply (hs (fun x => D.val (F l) x (X x)) (hcov.clm_bundle_apply hX)).congr
    intro z hz
    change T.continuousLinearMapAt ℝ (χ.symm z) (D.val (F l) (χ.symm z) (δ z v)) =
      T.continuousLinearMapAt ℝ (χ.symm z) (D.val (F l) (χ.symm z) (X (χ.symm z)))
    rw [← hδ v z hz]
  let B (z : Model 4) : Model 4 →L[ℝ] V →L[ℝ] V :=
    ∑ l : Fin r, (ContinuousLinearMap.smulRightL ℝ V V (coord l)).comp (R l z)
  have hB (z v : Model 4) (x : V) :
      B z v x = ∑ l : Fin r, coord l x • R l z v := by
    unfold B
    simp only [_root_.sum_apply]
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · apply contDiffOn_clm_apply.mpr
    intro v
    apply contDiffOn_clm_apply.mpr
    intro x
    simp_rw [hB]
    exact ContDiffOn.sum fun l _ => ContDiffOn.const_smul (coord l x) (hR l v)
  · intro z hz i k l
    have hb (v : Model 4) : B z v (b l) = R l z v := by
      rw [hB]
      change (∑ j : Fin r, b.repr (b l) j • R j z v) = _
      simp [Finsupp.single_apply]
    change b.repr (B z (S4StereographicMetric.basis i) (b l)) k = _
    rw [hb, ← show EuclideanSpace.basisFun (Fin 4) ℝ i = S4StereographicMetric.basis i from
      EuclideanSpace.basisFun_apply _ _ i]
    change b.repr (T.continuousLinearMapAt ℝ (χ.symm z)
      (D.val (F l) (χ.symm z) (chartFrame a z i))) k = _
    rw [T.continuousLinearMapAt_apply_of_mem ℝ hz.2]
    rfl
  intro Y hY
  have hy := hs Y hY.contMDiffOn
  refine ⟨hy, ?_⟩
  intro z hz v
  let q := χ.symm z
  let w := δ z v
  let f (k : Fin r) (x : P) := T.localFrameCoeff (𝓡 4) b k x (Y x)
  have hd := (hy.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  apply b.repr.injective
  apply Finsupp.ext
  intro k
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f k) q :=
    mdifferentiableAt_localFrameCoeff b hz.2 (hY.mdifferentiableAt (by simp)) k
  have hchain := EndTensorChartWeakGreen.scalarCoordinate_chain (G := G) a (f k) z hz.1 hf v
  have hev : f k ∘ χ.symm =ᶠ[𝓝 z] coord k ∘ read Y := by
    filter_upwards [hu.mem_nhds hz] with y hy'
    exact hc Y y hy' k
  have hder : mvfderiv (𝓡 4) (f k) q w = coord k (fderiv ℝ (read Y) z v) := by
    change mvfderiv (𝓡 4) (f k) q (nativeChartCoordinateField (𝓡 4) a v (χ.symm z)) =
      fderiv ℝ (f k ∘ χ.symm) z v at hchain
    rw [hδ v z hz, hev.fderiv_eq, ((coord k).hasFDerivAt.comp z hd.hasFDerivAt).fderiv] at hchain
    exact hchain
  have hsum (l : Fin r) :
      T.localFrameCoeff (𝓡 4) b k q (D.val (T.localFrame b l) q w) = coord k (R l z v) := by
    rw [← adjoint_nativeConnection_frameSection_eq_localFrame E J A D a q b l hz.2]
    let X := nativeChartCoordinateField (𝓡 4) a v
    have he := hc (fun x => D.val (F l) x (X x)) z hz k
    change T.localFrameCoeff (𝓡 4) b k q (D.val (F l) q (X (χ.symm z))) =
      coord k (T.continuousLinearMapAt ℝ q (D.val (F l) q (X (χ.symm z)))) at he
    unfold X at he
    rw [hδ v z hz] at he
    exact he
  have hout : T.localFrameCoeff (𝓡 4) b k q (D.val Y q w) =
      coord k (T.continuousLinearMapAt ℝ q (D.val Y q w)) := by
    have he := hc (fun x => D.val Y x (nativeChartCoordinateField (𝓡 4) a v x)) z hz k
    change T.localFrameCoeff (𝓡 4) b k q (D.val Y q (nativeChartCoordinateField (𝓡 4) a v (χ.symm z))) =
      coord k (T.continuousLinearMapAt ℝ q (D.val Y q (nativeChartCoordinateField (𝓡 4) a v (χ.symm z)))) at he
    rw [hδ v z hz] at he
    exact he
  have hform := adjoint_nativeConnection_localFrame_formula E J A D a q b hz.2 Y
    (hY.mdifferentiableAt (by simp)) w k
  change T.localFrameCoeff (𝓡 4) b k q (D.val Y q w) =
    mvfderiv (𝓡 4) (f k) q w + ∑ l : Fin r,
      T.localFrameCoeff (𝓡 4) b k q (D.val (T.localFrame b l) q w) * f l q at hform
  change coord k (fderiv ℝ (read Y) z v + B z v (read Y z)) =
    coord k (T.continuousLinearMapAt ℝ q (D.val Y q w))
  rw [← hout, hform, hder, hB, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, smul_eq_mul, hsum l, mul_comm]
  exact congrArg (fun t => coord k (R l z v) * t) (hc Y z hz l).symm

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
