import KnotHolonomy.ProofExecution20261113.OriginalTubeHolonomyHasItsActualCovariantCurvatureInsertion
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedTransportFormulaIsTheActualWeightedAtomInEveryMovingFrame
import KnotHolonomy.ProofExecution20261113.B2825OriginalWholeDiskMeasureDomination
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 23000000
set_option maxRecDepth 15000

open Set Filter Topology MeasureTheory Matrix Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold unitInterval BigOperators ENNReal
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open B2900ActualCommonArcTransport
open OriginalTubeHolonomyHasItsActualCovariantCurvatureInsertion
open OriginalOneFixedTransportFormulaIsTheActualWeightedAtomInEveryMovingFrame
open B2825OriginalWholeDiskMeasureDomination
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedAtomPathsHaveTheirActualCurvatureInsertionAndTubeMass

/-- One source-free consumer exposes both facts about the same original
generator. The true g-conjugated sheet formula and actual normalized signed
and whole-period paths are retained, together with the genuine original
whole-period tube mass with the transverse integral taken after the clock. -/
theorem the_same_original_atom_has_its_actual_signed_curvature_paths_and_integrated_tube_bound :
    (∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
      (r : ℝ), 0 < r → r < 1 → ContDiff ℝ ∞ G.disk_density.density →
      (∀ z : ℂ, r ≤ ‖z‖ → G.disk_density.density z = 0) →
    let I₀ := Option (Fin G.arity)
    let slot := fun (u : I₀) => u.getD ⟨0,G.arity_pos⟩
    ∃ (δ : ℝ) (m : I₀ → ℕ)
      (H : ∀ u, Fin (m u) → OpenPartialHomeomorph (ℝ × ℂ) (Complement K))
      (b : ∀ u, Fin (m u) → Complement K → ℝ)
      (Φ : I₀ → (Fin G.arity → Matrix2) → Matrix2)
      (d : I₀ → Fin 3 → ℝ × ℂ → ℝ),
      0 < δ ∧ δ < G.tori.eta ∧ δ ≤ 1/4 ∧
      (∀ (u : I₀) j, let q := G.tori.q (slot u)
        (H u j).source ⊆ {x : ℝ × ℂ | ‖x.2‖ < 1} ∧
        EqOn (H u j) q (H u j).source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (H u j).symm (H u j).target ∧
        (∀ p ∈ (H u j).target, q ((H u j).symm p) = p) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (b u j) ∧ HasCompactSupport (b u j) ∧
        tsupport (b u j) ⊆ (H u j).target ∧
        ∀ p ∈ tsupport (b u j), let x := (H u j).symm p
          ‖x.2‖ ≤ r ∧ Option.elim u (|x.1| < δ) (fun _ => x.1 ∈ Ioo (0:ℝ) 1)) ∧
      (∀ u, ContDiff ℝ ∞ (Φ u) ∧ (∀ Q, Φ u Q ∈ su2) ∧
        ∀ k, ContDiffOn ℝ ∞ (d u k) ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      (∀ (P : WeightedFamily K) (i₀ : ℕ), P.generator i₀ = G →
        ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K)
          (p : Complement K) (g : SU2) (k : Fin 3),
          let Y := V.gradient (lp.single 1 i₀ (P.weight i₀)) A
          (g : Matrix2) * Y.val p (patchedConeFrame K (ν:ℝ) 1 p k) * (g : Matrix2)ᴴ =
            ∑ u : I₀, ∑ j, let x := (H u j).symm p
              if hz : ‖x.2‖ < 1 then
                let U := nativeSlotSeamTransport G A x.2 hz.le δ (slot u) x.1
                let J := (g : Matrix2) * U
                b u j p • d u k x • Φ u (fun i =>
                  J * (intrinsicHolonomyTuple G A x.2 hz.le i : Matrix2) * Jᴴ)
              else 0) ∧
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          [NormedAddCommGroup F] [NormedSpace ℝ F]
          (V : Set E) (_hV : IsOpen V) (O : Set F) (_hO : IsOpen O)
          (Q : ℝ × E → F) (_hQ : ContDiffOn ℝ ∞ Q (univ ×ˢ V))
          (_hMap : MapsTo Q (univ ×ˢ V) O)
          (A : F → F →L[ℝ] Matrix2) (_hA : ContDiffOn ℝ ∞ A O)
          (_hLie : ∀ p ∈ O, ∀ u, A p u ∈ su2)
          (i : Fin G.arity) (a : E → ℝ) (z : E → ℂ) (R : E → SmoothConnection K)
          (hparam : ∀ y ∈ V, a y ∈ Icc (-δ) 1 ∧ ‖z y‖ ≤ 1),
        let path := fun (y : E) (s : ℝ) => G.tori.q i (a y * s,z y)
        (∀ y ∈ V, ∀ s ∈ Icc (0:ℝ) 1,
          pullbackForm Q A (s,y) (1,0) =
            (R y).val (path y s) (realCurveTangent (𝓡 3) (path y) s)) →
        ∃ (Y : E → Matrix2) (U : E → ℝ → Matrix2),
          (∀ (y : E) (hy : y ∈ V),
            Y y = nativeSlotSeamTransport G (R y) (z y) (hparam y hy).2 δ i (a y) ∧
            (a y = 1 → Y y = (intrinsicHolonomyTuple G (R y) (z y) (hparam y hy).2 i : Matrix2))) ∧
          (∀ y ∈ V,
            U y 0 = 1 ∧ U y 1 = Y y ∧ ∀ s ∈ Icc (0:ℝ) 1, U y s ∈ SU2 ∧
              HasDerivWithinAt (U y)
                (-((R y).val (path y s) (realCurveTangent (𝓡 3) (path y) s) * U y s))
                (Icc (0:ℝ) 1) s) ∧
          ∀ y ∈ V, ∀ v : E,
            let k := fun s : ℝ => matrixFormCurvature A (Q (s,y))
              (fderiv ℝ Q (s,y) (1,0)) (fderiv ℝ Q (s,y) (0,v))
            let D := fderiv ℝ Y y v + pullbackForm Q A (1,y) (0,v) * Y y -
              Y y * pullbackForm Q A (0,y) (0,v)
            DifferentiableAt ℝ Y y ∧
              D = Y y * (∫ s in (0:ℝ)..1, (U y s)ᴴ * k s * U y s) ∧
              ‖D‖ ≤ 8 * ∫ s in (0:ℝ)..1, ‖k s‖) ∧
    (∀ (K : Representative) (G : IntrinsicGenerator K) (ν : ℝ), ν ≠ 0 →
      ∀ i : Fin G.arity,
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ f : Complement K → ℝ≥0∞, Measurable f →
            (∫⁻ z in Metric.closedBall (0 : ℂ) 1,
               ∫⁻ s in Icc (0:ℝ) 1, f (G.tori.q i (s,z))) ≤
            ENNReal.ofReal C * ∫⁻ p, f p ∂patchedConeMeasure K ν) := by
  constructor
  · intro K ν hν G r hr hr1 hρ hs I₀ slot
    obtain ⟨δ,m,H,b,Φ,d,hδ,hη,hδ4,hSheets,hRead,⟨hLaunch,_hParamSmooth⟩,hAtom⟩ :=
      the_true_weighted_atom_is_a_smooth_finite_readout_of_signed_paths_and_whole_periods
        ν hν G r hr hr1 hρ hs
    refine ⟨δ,m,H,b,Φ,d,hδ,hη,hδ4,hSheets,hRead,?_,?_⟩
    · intro P i₀ hi V A p g k
      exact hAtom P i₀ hi V A p g k
    intro E F _ _ _ _ V hV O hO Q hQ hMap A hA hLie i a z R hparam path hReadVel
    let T := pullbackForm Q A
    have hV' : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
    have hT : ContDiffOn ℝ ∞ T (univ ×ˢ V) :=
      (hA.comp hQ hMap).clm_comp (hQ.fderiv_of_isOpen hV' (by simp))
    have hTLie : ∀ p ∈ (univ : Set ℝ) ×ˢ V, ∀ u, T p u ∈ su2 := by
      intro p hp u
      exact pullbackForm_mem_su2 Q A p u (hLie _ (hMap hp))
    obtain ⟨B,hB,hReadB,hCov⟩ :=
      the_same_tube_endpoint_has_its_actual_covariant_curvature_integral V hV T hT hTLie
    let Y := fun y => (nonflatMatrixHolonomy (B y) (hB y) : Matrix2)
    let U := fun y => nonflatMatrixTransport (B y) (hB y)
    have hvel (y : E) (hy : y ∈ V) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
        matrixTimeExtend (B y) s = (R y).val (path y s) (realCurveTangent (𝓡 3) (path y) s) := by
      let s₀ : I := ⟨s,hs⟩
      change matrixTimeExtend (B y) (s₀ : ℝ) = _
      rw [matrixTimeExtend_coe, hReadB y s₀ hy]
      exact hReadVel y hy s hs
    have hunique (y : E) (hy : y ∈ V) (Z : ℝ → Matrix2) (h0 : Z 0 = 1)
        (hZ : ∀ s ∈ Icc (0:ℝ) 1, Z s ∈ SU2 ∧
          HasDerivWithinAt Z
            (-((R y).val (path y s) (realCurveTangent (𝓡 3) (path y) s) * Z s))
            (Icc (0:ℝ) 1) s) : Z 1 = Y y := by
      apply nonflatMatrixTransport_unique (B y) (hB y) Z h0 _ (by norm_num)
      intro s hs
      rw [hvel y hy s hs]
      exact (hZ s hs).2
    refine ⟨Y,U,?_,?_,?_⟩
    · intro y hy
      have h := (hLaunch i (z y) (hparam y hy).2 (a y)).2.2.2.2 (R y)
      obtain ⟨S,h0,h1,hS⟩ := h.2 ((hparam y hy).1)
      refine ⟨(hunique y hy S h0 hS).symm.trans h1, ?_⟩
      intro ha
      obtain ⟨W,hW0,hW1,hW⟩ := h.1
      have hPath (s : ℝ) : G.tori.q i ((1:ℝ)*s,z y) = path y s := by simp only [path,ha]
      have hPaths : (fun s : ℝ => G.tori.q i ((1:ℝ)*s,z y)) = path y := funext hPath
      change ∀ s ∈ Icc (0:ℝ) 1, W s ∈ SU2 ∧
        HasDerivWithinAt W (-((R y).val ((fun s : ℝ => G.tori.q i ((1:ℝ)*s,z y)) s)
          (realCurveTangent (𝓡 3) (fun s : ℝ => G.tori.q i ((1:ℝ)*s,z y)) s) * W s))
          (Icc (0:ℝ) 1) s at hW
      rw [hPaths] at hW
      exact (hunique y hy W hW0 hW).symm.trans hW1
    · intro y hy
      refine ⟨nonflatMatrixTransport_initial _ _,rfl,?_⟩
      intro s hs
      refine ⟨nonflatMatrixTransport_mem_SU2 _ _ hs,?_⟩
      rw [← hvel y hy s hs]
      exact nonflatMatrixTransport_hasDerivWithinAt _ _ hs
    · intro y hy v k D
      have h := hCov y hy v
      have hk (s : ℝ) : matrixFormCurvature T (s,y) (1,0) (0,v) = k s := by
        apply matrixFormCurvature_pullback_on_open Q A hV' hO hMap
          (hA.differentiableOn (by simp)) (hQ.of_le (by simp))
        exact ⟨mem_univ _,hy⟩
      dsimp only at h
      simpa only [hk] using h
  · intro K G ν hν i
    obtain ⟨C,hC,hq,hMap⟩ :=
      each_original_full_disk_holonomy_tube_has_actual_physical_volume_domination K G ν hν i
    refine ⟨C,hC,?_⟩
    intro f hf
    let J := Icc (0:ℝ) 1
    let W := Metric.closedBall (0:ℂ) 1
    let μ := (volume : Measure (ℝ × ℂ)).restrict (J ×ˢ W)
    let q := G.tori.q i
    let v := patchedConeMeasure K ν
    have hμ : ((volume : Measure ℝ).restrict J).prod ((volume : Measure ℂ).restrict W) = μ :=
      Measure.prod_restrict _ _
    have hG : AEMeasurable (fun p => f (q p))
        (((volume : Measure ℝ).restrict J).prod ((volume : Measure ℂ).restrict W)) := by
      rw [hμ]
      exact hf.comp_aemeasurable hq
    calc
      _ = ∫⁻ p, f (q p) ∂μ := by rw [← hμ, lintegral_prod_symm _ hG]
      _ = ∫⁻ p, f p ∂Measure.map q μ := (lintegral_map' hf.aemeasurable hq).symm
      _ ≤ ∫⁻ p, f p ∂(ENNReal.ofReal C • v) := lintegral_mono' hMap le_rfl
      _ = _ := lintegral_smul_measure _ _

end KnotHolonomy.ProofExecution20261113.OriginalSignedAtomPathsHaveTheirActualCurvatureInsertionAndTubeMass
