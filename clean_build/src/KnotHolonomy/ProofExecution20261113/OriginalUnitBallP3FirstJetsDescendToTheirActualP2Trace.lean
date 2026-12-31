import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball Sphere μ σ)

abbrev Jet (p : ℝ≥0∞) := Lp V p μ × (Fin 4 → Lp V p μ)

def weakJet {p : ℝ≥0∞} (a : Jet p) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
      -(∫ x : E4, fderiv ℝ ψ x (S4StereographicMetric.basis i) • a.1 x ∂μ)

def smoothRead {p : ℝ≥0∞} (a : Jet p) (F : E4 → V) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
  ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ]
    fun x => fderiv ℝ F x (S4StereographicMetric.basis i)

def actualTraceGraph {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (Jet p)) (tr : X →L[ℝ] Lp V p σ) : Prop :=
  (X : Set (Jet p)) = {a | weakJet a} ∧
  (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → smoothRead a.val F →
    (fun θ : Sphere => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
  (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
    (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ smoothRead (v m).val (F m)) ∧
      Tendsto v atTop (nhds a))

def ExpectedActualUnitBallFiniteMeasureP3P2Reads : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (I₀ : Lp V 3 μ →L[ℝ] Lp V 2 μ) (Iσ : Lp V 3 σ →L[ℝ] Lp V 2 σ),
    (∀ a : Lp V 3 μ, (fun x : E4 => I₀ a x) =ᵐ[μ] fun x => a x) ∧
    (∀ b : Lp V 3 σ, (fun θ : Sphere => Iσ b θ) =ᵐ[σ] fun θ => b θ)

def ExpectedActualP3FirstJetDescendsToSameP2Trace : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X₂ : Submodule ℝ (Jet 2)) (tr₂ : X₂ →L[ℝ] Lp V 2 σ)
    (X₃ : Submodule ℝ (Jet 3)) (tr₃ : X₃ →L[ℝ] Lp V 3 σ),
    actualTraceGraph X₂ tr₂ → actualTraceGraph X₃ tr₃ →
    ∃ I : X₃ →L[ℝ] X₂,
      (∀ a : X₃, ((fun x : E4 => (I a).val.1 x) =ᵐ[μ] fun x => a.val.1 x) ∧
        (∀ i : Fin 4, (fun x : E4 => (I a).val.2 i x) =ᵐ[μ] fun x => a.val.2 i x) ∧
        ((fun θ : Sphere => tr₂ (I a) θ) =ᵐ[σ] fun θ => tr₃ a θ)) ∧
      ∀ (a : Fin 4 → X₃) (n : Sphere → Fin 4 → ℝ),
        (fun θ : Sphere => ∑ j : Fin 4, n θ j • tr₂ (I (a j)) θ) =ᵐ[σ]
          fun θ => ∑ j : Fin 4, n θ j • tr₃ (a j) θ

set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

private def finiteP3P2 {α W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ν : Measure α) [IsFiniteMeasure ν] : Lp W 3 ν →L[ℝ] Lp W 2 ν :=
  let I : Lp W 3 ν →ₗ[ℝ] Lp W 2 ν :=
    { toFun := fun f => ⟨f.val, Lp.antitone (by norm_num : (2 : ℝ≥0∞) ≤ 3) f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  I.mkContinuous (ν univ ^ (1 / 6 : ℝ)).toReal <| by
    intro f
    have hExp : 1 / (2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (1 / 6 : ℝ) := by
      norm_num
    have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (2 : ℝ≥0∞) ≤ 3) (Lp.aestronglyMeasurable f)
    rw [hExp] at hLp
    have hFactor : ν univ ^ (1 / 6 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (measure_ne_top ν univ)
    change (eLpNorm f 2 ν).toReal ≤ (ν univ ^ (1 / 6 : ℝ)).toReal * (eLpNorm f 3 ν).toReal
    rw [mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hFactor) hLp

private theorem finiteP3P2_read {α W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ν : Measure α) [IsFiniteMeasure ν] (f : Lp W 3 ν) :
    (fun x : α => finiteP3P2 ν f x) =ᵐ[ν] fun x => f x := by
  exact Filter.EventuallyEq.rfl

theorem the_actual_unit_ball_and_sphere_have_their_p3_p2_lp_reads :
    ExpectedActualUnitBallFiniteMeasureP3P2Reads := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : IsFiniteMeasure μ := by
    constructor
    rw [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_ball_lt_top
  let _ : IsFiniteMeasure σ := by
    unfold OriginalMetricNormalZeroGraphHasItsActualP2Estimate.σ
    infer_instance
  exact ⟨finiteP3P2 μ, finiteP3P2 σ, finiteP3P2_read μ, finiteP3P2_read σ⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_same_p3_first_jets_descend_to_their_actual_p2_trace :
    ExpectedActualP3FirstJetDescendsToSameP2Trace := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro X₂ tr₂ X₃ tr₃ h₂ h₃
  obtain ⟨hX₂, hSmooth₂, _⟩ := h₂
  obtain ⟨hX₃, hSmooth₃, hDense₃⟩ := h₃
  obtain ⟨I₀, Iσ, hI₀, hIσ⟩ := the_actual_unit_ball_and_sphere_have_their_p3_p2_lp_reads
  let IJ : Jet 3 →L[ℝ] Jet 2 := I₀.prodMap
    (ContinuousLinearMap.pi fun j : Fin 4 => I₀.comp (ContinuousLinearMap.proj j))
  have hVal (a : Jet 3) :
      (fun x : E4 => (IJ a).1 x) =ᵐ[μ] fun x => a.1 x := hI₀ a.1
  have hSlope (a : Jet 3) (j : Fin 4) :
      (fun x : E4 => (IJ a).2 j x) =ᵐ[μ] fun x => a.2 j x := hI₀ (a.2 j)
  have hMember (a : X₃) : IJ a.val ∈ X₂ := by
    have ha : a.val ∈ (X₃ : Set (Jet 3)) := a.property
    rw [hX₃] at ha
    change weakJet a.val at ha
    change IJ a.val ∈ (X₂ : Set (Jet 2))
    rw [hX₂]
    change weakJet (IJ a.val)
    intro ψ hψ hSupport hBall i
    have hLeft : (fun x : E4 => ψ x • (IJ a.val).2 i x) =ᵐ[μ]
        (fun x => ψ x • a.val.2 i x) :=
      (hSlope a.val i).mono fun x hx => congrArg (fun c : V => ψ x • c) hx
    have hRight :
        (fun x : E4 => fderiv ℝ ψ x (S4StereographicMetric.basis i) • (IJ a.val).1 x) =ᵐ[μ]
          (fun x => fderiv ℝ ψ x (S4StereographicMetric.basis i) • a.val.1 x) :=
      (hVal a.val).mono fun x hx =>
        congrArg (fun c : V => fderiv ℝ ψ x (S4StereographicMetric.basis i) • c) hx
    rw [integral_congr_ae hLeft, integral_congr_ae hRight]
    exact ha ψ hψ hSupport hBall i
  let I := (IJ.comp X₃.subtypeL).codRestrict X₂ hMember
  have hTrace (a : X₃) : tr₂ (I a) = Iσ (tr₃ a) := by
    obtain ⟨F, v, hSmooth, hLim⟩ := hDense₃ a
    have hSame (m : ℕ) : tr₂ (I (v m)) = Iσ (tr₃ (v m)) := by
      obtain ⟨hF, hCompact, hRead₃⟩ := hSmooth m
      have hRead₂ : smoothRead (I (v m)).val (F m) :=
        ⟨(hVal (v m).val).trans hRead₃.1,
          fun j => (hSlope (v m).val j).trans (hRead₃.2 j)⟩
      apply Lp.ext
      exact (hSmooth₂ (I (v m)) (F m) hF hCompact hRead₂).trans
        (((hIσ (tr₃ (v m))).trans (hSmooth₃ (v m) (F m) hF hCompact hRead₃)).symm)
    have hLim₂ : Tendsto (fun m => tr₂ (I (v m))) atTop (nhds (tr₂ (I a))) :=
      (tr₂.comp I).continuous.continuousAt.tendsto.comp hLim
    have hLim₃ : Tendsto (fun m => Iσ (tr₃ (v m))) atTop (nhds (Iσ (tr₃ a))) :=
      (Iσ.comp tr₃).continuous.continuousAt.tendsto.comp hLim
    have hSeq : (fun m => tr₂ (I (v m))) = (fun m => Iσ (tr₃ (v m))) := funext hSame
    rw [← hSeq] at hLim₃
    exact tendsto_nhds_unique hLim₂ hLim₃
  have hTraceRead (a : X₃) :
      (fun θ : Sphere => tr₂ (I a) θ) =ᵐ[σ] fun θ => tr₃ a θ := by
    rw [hTrace a]
    exact hIσ (tr₃ a)
  refine ⟨I, fun a => ⟨hVal a.val, hSlope a.val, hTraceRead a⟩, ?_⟩
  intro a n
  have hAll : ∀ᵐ θ ∂σ, ∀ j : Fin 4, tr₂ (I (a j)) θ = tr₃ (a j) θ :=
    Filter.eventually_all.mpr fun j => hTraceRead (a j)
  filter_upwards [hAll] with θ hθ
  exact Finset.sum_congr rfl fun j _ => congrArg (fun c : V => n θ j • c) (hθ j)

#print axioms the_actual_unit_ball_and_sphere_have_their_p3_p2_lp_reads
#print axioms the_same_p3_first_jets_descend_to_their_actual_p2_trace

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
