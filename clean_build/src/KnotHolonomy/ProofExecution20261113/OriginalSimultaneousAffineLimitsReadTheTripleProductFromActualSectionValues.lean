import KnotHolonomy.ProofExecution20261113.OriginalCountablePhysicalChangesHaveOneActualUnitaryAndOrderedLimit
import KnotHolonomy.ProofExecution20261113.OriginalSimultaneousGaugeWindowsRetainTheTripleProductOnEveryCommonOpenPart

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalCountablePhysicalChangesHaveOneActualUnitaryAndOrderedLimit
open OriginalSimultaneousGaugeWindowsRetainTheTripleProductOnEveryCommonOpenPart
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1300000
set_option maxHeartbeats 38000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSimultaneousAffineLimitsReadTheTripleProductFromActualSectionValues

universe u v w

private theorem realize_terminal_value
    {Γ : Type w} (initial terminal : Γ → V)
    (direct : V ≃ₗᵢ[ℝ] V)
    (hfull : Function.Surjective initial)
    (hread : ∀ γ, initial γ = direct (terminal γ))
    (z : V) :
    ∃ γ, initial γ = direct z ∧ terminal γ = z := by
  obtain ⟨γ, hγ⟩ := hfull (direct z)
  have ht : terminal γ = z := by
    apply direct.injective
    exact (hread γ).symm.trans hγ
  exact ⟨γ, hγ, ht⟩

private theorem compare_two_section_paths
    {I : Type u} {J₀ : Type v} {Γ : Type w}
    (src dst : I → J₀) (obs : J₀ → Γ → E4 → V)
    (F : I → OpenPartialHomeomorph E4 E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V)
    (i j k : I) (x : E4)
    (hik : src i = src k)
    (hij : dst i = src j)
    (hjk : dst j = dst k)
    (hpoint : F j (F i x) = F k x)
    (hfull : Function.Surjective (fun γ => obs (src i) γ x))
    (hi : ∀ γ, obs (src i) γ x = τ i x (obs (dst i) γ (F i x)))
    (hj : ∀ γ, obs (src j) γ (F i x) =
      τ j (F i x) (obs (dst j) γ (F j (F i x))))
    (hk : ∀ γ, obs (src k) γ x = τ k x (obs (dst k) γ (F k x))) :
    ∀ z, τ i x (τ j (F i x) z) = τ k x z := by
  have direct (γ : Γ) :
      obs (src i) γ x = τ k x (obs (dst k) γ (F k x)) := by
    rw [hik]
    exact hk γ
  intro z
  obtain ⟨γ, hstart, hend⟩ :=
    realize_terminal_value
      (fun γ => obs (src i) γ x)
      (fun γ => obs (dst k) γ (F k x))
      (τ k x) hfull direct z
  have hjend : obs (dst j) γ (F j (F i x)) = z := by
    rw [hjk, hpoint]
    exact hend
  have middle : obs (dst i) γ (F i x) = τ j (F i x) z := by
    calc
      obs (dst i) γ (F i x) = obs (src j) γ (F i x) := by rw [hij]
      _ = τ j (F i x) (obs (dst j) γ (F j (F i x))) := hj γ
      _ = τ j (F i x) z := congrArg (τ j (F i x)) hjend
  calc
    τ i x (τ j (F i x) z) = τ i x (obs (dst i) γ (F i x)) :=
      congrArg (τ i x) middle.symm
    _ = obs (src i) γ x := (hi γ).symm
    _ = τ k x z := hstart

private theorem composition_on_the_common_open_part
    {I : Type u} {J₀ : Type v} {Γ : Type w}
    (src dst : I → J₀) (obs : J₀ → Γ → E4 → V)
    (F : I → OpenPartialHomeomorph E4 E4) (O K : I → Set E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V)
    (hKO : ∀ i, K i ⊆ O i)
    (hobs : ∀ i x, x ∈ O i → ∀ γ,
      obs (src i) γ x = τ i x (obs (dst i) γ (F i x)))
    (i j k : I) (W : Set E4)
    (hfull : ∀ᵐ x ∂(volume : Measure E4).restrict (O i),
      Function.Surjective (fun γ => obs (src i) γ x))
    (hik : src i = src k)
    (hij : dst i = src j)
    (hjk : dst j = dst k)
    (hW : IsOpen W)
    (hi : W ⊆ K i) (hj : F i '' W ⊆ K j) (hk : W ⊆ K k)
    (hpoint : ∀ x ∈ W, F j (F i x) = F k x) :
    ∀ᵐ x ∂(volume : Measure E4).restrict W,
      F j (F i x) = F k x ∧ ∀ z, τ i x (τ j (F i x) z) = τ k x z := by
  have hWi : W ⊆ O i := hi.trans (hKO i)
  have hWj : F i '' W ⊆ O j := hj.trans (hKO j)
  have hWk : W ⊆ O k := hk.trans (hKO k)
  have hrestricted := ae_restrict_of_ae_restrict_of_subset hWi hfull
  filter_upwards [hrestricted, ae_restrict_mem hW.measurableSet] with x hsurj hx
  have hy : F i x ∈ O j := hWj (Set.mem_image_of_mem (F i) hx)
  have heq : F j (F i x) = F k x := hpoint x hx
  exact ⟨heq, compare_two_section_paths src dst obs F τ i j k x
    hik hij hjk heq hsurj
    (hobs i x (hWi hx))
    (hobs j (F i x) hy)
    (hobs k x (hWk hx))⟩

private theorem selected_relative_products
    {I : Type u} {J₀ : Type v}
    (src dst : I → J₀) (U₀ : J₀ → ℕ → E4 → SU2)
    (F : I → OpenPartialHomeomorph E4 E4) (O K : I → Set E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V)
    (T : I → E4 → Matrix2 →L[ℝ] Matrix2)
    (Ψ : I → E4 → SU2 → SU2)
    (R : I → ℕ → Fin 4 → E4 → Matrix2)
    (s r : ℕ → ℕ) (L : ∀ i, OverlapWindowLimit (K i))
    (hgeom : ∀ i, IsCompact (K i) ∧ K i ⊆ O i ∧ O i ⊆ Ball ∧
      O i ⊆ (F i).source ∧ ContDiffOn ℝ ∞ (F i) (F i).source ∧
      ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (hT : ∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
      (∀ x z, T i x (matrixRead z) = matrixRead (τ i x z)) ∧
      ∀ x ∈ O i, (∀ g : SU2, T i x (g : Matrix2) = (Ψ i x g : Matrix2)) ∧
        ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N)
    (hL : ∀ i, OverlapWindowLimitOf
      ((fun n => overlapGaugeValue (U₀ (src i) n)
        (fun x => Ψ i x (U₀ (dst i) n (F i x)))) ∘ s ∘ r)
      (R i ∘ s ∘ r) (L i))
    (i j k : I) (W : Set E4)
    (hik : src i = src k) (hij : dst i = src j) (hjk : dst j = dst k)
    (hW : IsOpen W)
    (hi : W ⊆ K i) (hj : F i '' W ⊆ K j) (hk : W ⊆ K k)
    (hcomp : ∀ᵐ x ∂(volume : Measure E4).restrict W,
      F j (F i x) = F k x ∧ ∀ z, τ i x (τ j (F i x) z) = τ k x z) :
    (∀ n x, x ∈ W → onAmbient ((L i).rep n) x *
      T i x (onAmbient ((L j).rep n) (F i x)) = onAmbient ((L k).rep n) x) ∧
    ∀ x ∈ W, onAmbient (L i).value x *
      T i x (onAmbient (L j).value (F i x)) = onAmbient (L k).value x := by
  let sampled := fun c => U₀ c ∘ s ∘ r
  let left := fun t => sampled (src t)
  let right := fun t => sampled (dst t)
  let rows := fun t => R t ∘ s ∘ r
  have hs : left i = left k := congrArg sampled hik
  have hm : right i = left j := congrArg sampled hij
  have ht : right j = right k := congrArg sampled hjk
  have windows (t : I) : OverlapWindowLimitOf
      (fun n => overlapGaugeValue (left t n) (fun x => Ψ t x (right t n (F t x))))
      (rows t) (L t) := hL t
  exact
    all_three_edges_of_the_selected_family_agree_on_every_open_part_even_without_a_closed_image_assumption
      O K F τ T Ψ left right rows L
      hgeom hT windows i j k W hs hm ht hW hi hj hk hcomp


theorem a_single_ordered_limit_on_all_edges_recovers_every_triple_from_the_same_surjective_section_values :
  ∀ {I : Type u} [Countable I] {J₀ : Type v} {Γ : Type w}
    (src dst : I → J₀) (obs : J₀ → Γ → E4 → V)
    (F : I → OpenPartialHomeomorph E4 E4) (O K : I → Set E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V) (b₀ : I → Fin 4 → E4 → V)
    (A B a b : I → ℕ → Fin 4 → E4 → V)
    (U₀ : J₀ → ℕ → E4 → SU2) (G G' : I → ℕ → GaugeSecondJet),
    let U := fun i => U₀ (src i)
    let U' := fun i => U₀ (dst i)
    let J := fun i => closure (O i)
    let D := fun i => F i '' J i
    let ν := fun i => (volume : Measure E4).restrict (O i)
    let P := fun i (k j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F i z) x (S4StereographicMetric.basis k)).ofLp j
    let y := fun i (n : ℕ) (k : Fin 4) (x : E4) =>
      τ i x (∑ j : Fin 4, P i k j x • b i n j (F i x)) + b₀ i k x
    let L₀ := fun i x => (τ i x).toContinuousLinearEquiv.toContinuousLinearMap
    let e := S4StereographicMetric.basis
    let gauge := fun (g : GaugeSecondJet) (z : E4 → SU2) (f w : Fin 4 → E4 → V) =>
      weakMatrixSecond g ∧ ((fun x => g.1 x) =ᵐ[μ] fun x => (z x : Matrix2)) ∧
        ∀ᵐ x ∂μ, ∀ j, g.2.1 j x =
          (z x : Matrix2) * matrixRead (f j x) - matrixRead (w j x) * (z x : Matrix2)
    (∀ i, ∀ᵐ x ∂ν i, Function.Surjective (fun γ => obs (src i) γ x)) →
    (∀ i x, x ∈ O i → ∀ γ, obs (src i) γ x = τ i x (obs (dst i) γ (F i x))) →
    (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
      ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧ O i ⊆ Ball ∧
      J i ⊆ (F i).source ∧ D i ⊆ Ball ∧ ContDiffOn ℝ ∞ (L₀ i) (F i).source ∧
      (∀ k, ContinuousOn (b₀ i k) (J i)) ∧ IsCompact (K i)) →
    (∀ i, ∀ᵐ x ∂ν i, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
      ∀ v : V, matrixRead (τ i x v) = M * matrixRead v * star M) →
    (∀ i, ∀ᵐ x ∂ν i, ∀ k v, (fderiv ℝ (L₀ i) x (e k)) v = bracket (τ i x v) (b₀ i k x)) →
    (∀ i n, ∀ᵐ x ∂ν i, ∀ k, A i n k x =
      τ i x (∑ j : Fin 4, P i k j x • B i n j (F i x)) + b₀ i k x) →
    (∀ i n, gauge (G i n) (U i n) (A i n) (a i n)) →
    (∀ i n, gauge (G' i n) (U' i n) (B i n) (b i n)) →
    ∀ (hKO : ∀ i, K i ⊆ O i)
      (u : ∀ i, ℕ → Fin 4 → (↥(J i) →ᵇ V)) (v : ∀ i, ℕ → Fin 4 → (↥(D i) →ᵇ V))
      (p : ∀ i, Fin 4 → (↥(J i) →ᵇ V)) (q : ∀ i, Fin 4 → (↥(D i) →ᵇ V)),
      let X := fun i (x : ↥(K i)) => (⟨x.1, subset_closure (hKO i x.property)⟩ : ↥(J i))
      let Z := fun i (x : ↥(K i)) =>
        (⟨F i x, Set.mem_image_of_mem (F i) (X i x).property⟩ : ↥(D i))
      (∀ i n k, ∀ᵐ x ∂(volume : Measure E4).restrict (J i),
        ∀ hx : x ∈ J i, u i n k ⟨x,hx⟩ = a i n k x) →
      (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (D i),
        ∀ hx : x ∈ D i, v i n j ⟨x,hx⟩ = b i n j x) →
      (∀ i k, Tendsto (fun n => u i n k) atTop (𝓝 (p i k))) →
      (∀ i j, Tendsto (fun n => v i n j) atTop (𝓝 (q i j))) →
      ∃ (T : I → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : I → E4 → SU2 → SU2),
        let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (U' i n (F i x)))
        let R := fun i n => overlapRelativeRow (h i n) (a i n) (y i n)
        (∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
          (∀ x v, T i x (matrixRead v) = matrixRead (τ i x v)) ∧
          ∀ x ∈ O i, (∀ w : SU2, T i x (w : Matrix2) = (Ψ i x w : Matrix2)) ∧
            ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N) ∧
        (∀ i n, MemLp (h i n) ⊤ (ν i) ∧
          ∀ k, MemLp (R i n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h i n) (R i n k) k) ∧
        ∀ s : ℕ → ℕ, StrictMono s →
          ∃ (r : ℕ → ℕ) (L : ∀ i, OverlapWindowLimit (K i)), StrictMono r ∧
            (∀ i, OverlapWindowLimitOf (h i ∘ s ∘ r) (R i ∘ s ∘ r) (L i) ∧
              (∀ x ∈ interior (K i), onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
              (∀ n k x, (L i).firstRep n k x =
                (L i).rep n x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • v i (s (r n)) j (Z i x)) + b₀ i k x) -
                  matrixRead (u i (s (r n)) k (X i x)) * (L i).rep n x) ∧
              ∀ k x, (L i).firstValue k x =
                (L i).value x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • q i j (Z i x)) + b₀ i k x) -
                  matrixRead (p i k (X i x)) * (L i).value x) ∧
            ∀ (i j k : I) (W : Set E4),
              src i = src k → dst i = src j → dst j = dst k →
              IsOpen W → W ⊆ K i → F i '' W ⊆ K j → W ⊆ K k →
              (∀ x ∈ W, F j (F i x) = F k x) →
              (∀ n x, x ∈ W → onAmbient ((L i).rep n) x * T i x (onAmbient ((L j).rep n) (F i x)) =
                onAmbient ((L k).rep n) x) ∧
              ∀ x ∈ W, onAmbient (L i).value x * T i x (onAmbient (L j).value (F i x)) =
                onAmbient (L k).value x := by
  intro I _ J₀ Γ src dst obs F O K τ b₀ A B a b U₀ G G'
    U U' J D ν P y L₀ e gauge
    hfull hobs hgeom hinner hdiff hAB hG hG'
    hKO u v p q X Z hu hv hp hq
  have transport :=
    the_same_weak_gauges_give_smooth_transport_and_one_ordered_subsequence_on_all_the_affine_overlaps
      F O K τ b₀ A B a b U U' G G'
      hgeom hinner hdiff hAB hG hG'
      hKO u v p q hu hv hp hq
  obtain ⟨T, Ψ, data⟩ := transport
  refine ⟨T, Ψ, ?_⟩
  intro h R
  have hT : ∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
      (∀ x z, T i x (matrixRead z) = matrixRead (τ i x z)) ∧
      ∀ x ∈ O i, (∀ g : SU2, T i x (g : Matrix2) = (Ψ i x g : Matrix2)) ∧
        ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N :=
    data.1
  refine ⟨hT, data.2.1, ?_⟩
  intro s hs
  obtain ⟨r, L, hr, limits⟩ := data.2.2 s hs
  refine ⟨r, L, hr, limits, ?_⟩
  have windows (t : I) :
      IsCompact (K t) ∧ K t ⊆ O t ∧ O t ⊆ Ball ∧ O t ⊆ (F t).source ∧
      ContDiffOn ℝ ∞ (F t) (F t).source ∧
      ContDiffOn ℝ ∞ (F t).symm (F t).target := by
    obtain ⟨hf, hinv, _, hball, hcl, _, _, _, hcompact⟩ := hgeom t
    have inside : O t ⊆ (F t).source := fun _ hx => hcl (subset_closure hx)
    exact ⟨hcompact, hKO t, hball, inside, hf, hinv⟩
  have selected (t : I) :
      OverlapWindowLimitOf (h t ∘ s ∘ r) (R t ∘ s ∘ r) (L t) :=
    (limits t).1
  intro i j k W hik hij hjk hW hi hj hk hpoint
  have composition :=
    composition_on_the_common_open_part src dst obs F O K τ hKO hobs
      i j k W (hfull i) hik hij hjk hW hi hj hk hpoint
  exact selected_relative_products src dst U₀ F O K τ T Ψ R s r L
    windows hT selected i j k W hik hij hjk hW hi hj hk composition

end KnotHolonomy.ProofExecution20261113.OriginalSimultaneousAffineLimitsReadTheTripleProductFromActualSectionValues
