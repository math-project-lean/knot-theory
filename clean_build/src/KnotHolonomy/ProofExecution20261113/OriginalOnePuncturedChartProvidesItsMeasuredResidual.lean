import KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
import KnotHolonomy.Dots.Development.SphereIntegration.ArclengthSpatialCoordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import KnotHolonomy.ProofExecution20261113.OriginalADeckInvariantGaugeDescendsWithTheSameError
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open private Raw Smooth Read extend_smooth_near from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U spin δ from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Window Window.i Window.j Window.π Frame Frame.D Frame.π Frame.G Frame.smooth Frame.op Frame.inv from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private Full Room Room.D₀ from
  KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
open private readA μ from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
open private E AM size U Radius Radius.ae from
  KnotHolonomy.ProofExecution20261113.OriginalThePuncturedCutCostsOnlyOneSmallError
open MeasureTheory
open scoped ENNReal
open private K₁ Punctured Punctured.mk Punctured.invariant Punctured.regular Punctured.bounded from
  KnotHolonomy.ProofExecution20261113.OriginalADeckInvariantGaugeDescendsWithTheSameError
open private Pulled Pulled.mk row Forward Backward unpackCost unpack_nn residual_identity d from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open KnotHolonomy.ProofExecution20261113.OriginalADeckInvariantGaugeDescendsWithTheSameError

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual

section

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
variable {ν : Measure α} {μ μ' : Measure β} {p : ℝ≥0∞} {π₀ : α → β} {c : ℝ}

private def cost (p : ℝ≥0∞) (c : ℝ) : ℝ := ((ENNReal.ofReal c) ^ (1 / p).toReal).toReal

private theorem cost_nn (p : ℝ≥0∞) (c : ℝ) : 0 ≤ cost p c := ENNReal.toReal_nonneg

private theorem changeNorm (hp0 : p ≠ 0) (hp : p ≠ (⊤ : ℝ≥0∞))
    (h : μ' ≤ ENNReal.ofReal c • μ) {M : β → ℝ} (hM : MemLp M p μ) :
    MemLp M p μ' ∧ lpNorm M p μ' ≤ cost p c * lpNorm M p μ := by
  have hs := hM.smul_measure (ENNReal.ofReal_ne_top (r := c))
  refine ⟨hs.mono_measure h,?_⟩
  have hle := ENNReal.toReal_mono hs.eLpNorm_ne_top (eLpNorm_mono_measure M h)
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp,smul_eq_mul,
    ENNReal.toReal_mul] at hle
  exact hle

private theorem pullAE (hπ₀ : AEMeasurable π₀ ν)
    (h : Measure.map π₀ ν ≤ ENNReal.ofReal c • μ) {P : β → Prop}
    (ha : ∀ᵐ y ∂μ, P y) : ∀ᵐ x ∂ν, P (π₀ x) :=
  (Measure.tendsto_ae_map hπ₀).eventually
    ((Measure.ae_smul_measure ha (ENNReal.ofReal c)).filter_mono (ae_mono h))

private theorem pullNorm (hp0 : p ≠ 0) (hp : p ≠ (⊤ : ℝ≥0∞))
    (hπ₀ : AEMeasurable π₀ ν) (h : Measure.map π₀ ν ≤ ENNReal.ofReal c • μ)
    {M : β → ℝ} (hM : MemLp M p μ) :
    MemLp (M ∘ π₀) p ν ∧ lpNorm (M ∘ π₀) p ν ≤ cost p c * lpNorm M p μ := by
  obtain ⟨hm,hb⟩ := changeNorm hp0 hp h hM
  refine ⟨hm.comp_of_map hπ₀,?_⟩
  rw [← toReal_eLpNorm,← eLpNorm_map_measure hm.aestronglyMeasurable hπ₀]
  exact hb

private theorem pushNorm (hp0 : p ≠ 0) (hp : p ≠ (⊤ : ℝ≥0∞))
    (hπ₀ : AEMeasurable π₀ ν) (h : μ ≤ ENNReal.ofReal c • Measure.map π₀ ν)
    {g : β → ℝ} (hg : Measurable g) {M : α → ℝ} (hM : MemLp M p ν)
    (hb : ∀ᵐ x ∂ν, ‖g (π₀ x)‖ ≤ M x) :
    MemLp g p μ ∧ lpNorm g p μ ≤ cost p c * lpNorm M p ν := by
  have hg' : AEStronglyMeasurable g (Measure.map π₀ ν) := hg.aestronglyMeasurable
  have hc := hg'.comp_aemeasurable hπ₀
  have hm := (memLp_map_measure_iff hg' hπ₀).2 (hM.mono' hc hb)
  obtain ⟨hh,hb'⟩ := changeNorm hp0 hp h hm
  refine ⟨hh,hb'.trans (mul_le_mul_of_nonneg_left ?_ (cost_nn _ _))⟩
  rw [← toReal_eLpNorm,eLpNorm_map_measure hg' hπ₀]
  exact ENNReal.toReal_mono hM.eLpNorm_ne_top (eLpNorm_mono_ae_real hc hb)

private theorem mulNorm {a : ℝ} (ha : 0 ≤ a) {M : α → ℝ} (hM : MemLp M p ν) :
    MemLp (fun x => a * M x) p ν ∧
      lpNorm (fun x => a * M x) p ν = a * lpNorm M p ν := by
  refine ⟨hM.const_mul a,?_⟩
  simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_of_nonneg ha]
    using (lpNorm_const_smul a M ν (p := p))

private theorem extendNorm {D : Set α} (hD : MeasurableSet D) {M : α → ℝ}
    (hM : MemLp M p (ν.restrict D)) :
    MemLp (D.indicator M) p ν ∧ lpNorm (D.indicator M) p ν = lpNorm M p (ν.restrict D) := by
  refine ⟨(memLp_indicator_iff_restrict hD).2 hM,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_indicator_eq_eLpNorm_restrict hD,toReal_eLpNorm]

end

section

variable {K : Representative} {O : Set (Complement K)} {ν : ℕ}
    {ρ : ℍ →L[ℝ] Matrix2} {ψ : Matrix2 →L[ℝ] ℍ}
    {A J : SmoothConnection K} {g : Complement K → ℍ}

private def err (ψ : Matrix2 →L[ℝ] ℍ) (J A : SmoothConnection K)
    (g : Complement K → ℍ) (p : Complement K) := δ (readA ψ J) (readA ψ A) g p

private def major (ν : ℕ) (O : Set (Complement K)) (ψ : Matrix2 →L[ℝ] ℍ)
    (J A : SmoothConnection K) (g : Complement K → ℍ) : Complement K → ℝ :=
  O.indicator (fun p => ∑ k, ‖err ψ J A g p (row ν p k)‖)

private theorem major_nn (p : Complement K) : 0 ≤ major ν O ψ J A g p :=
  indicator_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) p

private theorem major_rows (p) (hp : p ∈ O) (i : Fin 3) :
    ‖err ψ J A g p (row ν p i)‖ ≤ major ν O ψ J A g p := by
  rw [major,indicator_of_mem hp]
  exact Finset.single_le_sum (f := fun j : Fin 3 => ‖err ψ J A g p (row ν p j)‖)
    (fun j _ => norm_nonneg (err ψ J A g p (row ν p j))) (Finset.mem_univ i)

private theorem major_vel (p) (hp : p ∈ O) (w : TangentSpace (𝓡 3) p) (R : ℝ)
    (hc : ∃ c : Fin 3 → ℝ, w = ∑ i, c i • row ν p i ∧ ∀ i, |c i| ≤ R) :
    ‖err ψ J A g p w‖ ≤ R * major ν O ψ J A g p := by
  obtain ⟨c,hw,hc⟩ := hc
  have h : err ψ J A g p w = ∑ i, c i • err ψ J A g p (row ν p i) := by
    rw [hw]
    simp only [err,δ,readA,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [h,major,indicator_of_mem hp,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

private theorem major_measurable (hν : 0 < (ν : ℝ)) (ho : IsOpen O)
    (hg : ∀ p ∈ O, Smooth g p) : Measurable (major ν O ψ J A g) := by
  classical
  unfold major
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuous_zero.continuousOn ho.measurableSet
  refine continuousOn_finsetSum _ fun i _ => ContinuousOn.norm ?_
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hf := patchedConeFrame_contMDiff K hν.ne' 1 i
  have hs (B : SmoothConnection K) :
      Continuous (fun p => readA ψ B p (row ν p i)) :=
    ψ.continuous.comp (B.property.2.comp hf).continuous
  have hv : ContinuousAt (fun q => mvfderiv (𝓡 3) g q (row ν q i)) p := by
    obtain ⟨W,hW,he,_⟩ := extend_smooth_near g p (eventually_of_mem (ho.mem_nhds hp) hg)
    have hcoord := (contMDiff_snd_tangentBundle_modelSpace ℍ 𝓘(ℝ,ℍ) (n := ∞)).comp
      (hW.contMDiff_tangentMap (m := ∞) (by simp))
    have ht : Continuous (fun q => mvfderiv (𝓡 3) W q (row ν q i)) :=
      (hcoord.comp hf).continuous
    apply ht.continuousAt.congr
    filter_upwards [he.eventuallyEq_nhds] with q hq
    rw [mvfderiv_eq_of_eventuallyEq (𝓡 3) hq]
  have hg' := (hg p hp).continuousAt
  exact (hv.add ((hs J).continuousAt.mul hg')).sub (hg'.mul (hs A).continuousAt)

private theorem major_L6 {U : Set (Complement K)} (hν : 0 < (ν : ℝ)) (h : Read ρ ψ)
    (F : Frame U (readA ψ J)) (a) (ha : Pulled ρ ψ A J F a)
    (W : Set E) (hW : IsOpen W) (hWD : W ⊆ (Frame.D F)) (hO : IsOpen ((Frame.π F) '' W))
    (V : E → ℍ) (hg : ∀ p ∈ (Frame.π F) '' W, Smooth g p)
    (hV : ∀ x ∈ W, V x = spin ((Frame.G F) x) (g ((Frame.π F) x)))
    (m : Measure E) (hw : ∀ᵐ x ∂m, x ∈ W) (c C : ℝ) (hC : 0 ≤ C)
    (hback : Backward ν (Frame.π F) W C) (hπ : AEMeasurable (Frame.π F) m)
    (hm : (μ K ν).restrict ((Frame.π F) '' W) ≤ ENNReal.ofReal c • Measure.map (Frame.π F) m)
    (M : E → ℝ) (hM : MemLp M 6 m)
    (hb : ∀ᵐ x ∂m, ∀ v : E, ‖fderiv ℝ V x v - V x * ψ (a x v)‖ ≤ M x * ‖v‖) :
    MemLp (major ν ((Frame.π F) '' W) ψ J A g) 6 (μ K ν) ∧
    lpNorm (major ν ((Frame.π F) '' W) ψ J A g) 6 (μ K ν) ≤
      cost 6 c * (3 * C * lpNorm M 6 m) := by
  obtain ⟨hm',hh⟩ := mulNorm (a := 3*C) (by positivity) hM.norm
  have he : ∀ᵐ x ∂m, ‖major ν ((Frame.π F) '' W) ψ J A g ((Frame.π F) x)‖ ≤ 3*C * ‖M x‖ := by
    filter_upwards [hw,hb] with x hx hx'
    rw [Real.norm_of_nonneg (major_nn _),major,indicator_of_mem (mem_image_of_mem _ hx)]
    refine (Finset.sum_le_sum (g := fun _ : Fin 3 => ‖M x‖ * C) ?_).trans_eq ?_
    · intro i _
      obtain ⟨v,hv,hb'⟩ := hback x hx i
      rw [← hv]
      change ‖δ (readA ψ J) (readA ψ A) g ((Frame.π F) x) (d F x v)‖ ≤ _
      rw [residual_identity h A F a ha W hW hWD V g hg hV x hx v]
      exact (hx' v).trans (mul_le_mul (le_abs_self _) hb' (norm_nonneg _) (norm_nonneg _))
    · simp [Finset.sum_const]
      ring
  obtain ⟨hl,hb'⟩ := pushNorm (by norm_num) (by norm_num) hπ hm
    (major_measurable (ψ := ψ) (J := J) (A := A) hν hO hg) hm' he
  obtain ⟨hu,hn⟩ := extendNorm hO.measurableSet hl
  simp only [major,indicator_indicator,inter_self] at hu hn
  refine ⟨hu,hn.trans_le (hb'.trans_eq ?_)⟩
  rw [hh,lpNorm_norm hM.aestronglyMeasurable]

end

private abbrev vol := (volume : Measure E).restrict U

private def Supply (ψ : Matrix2 →L[ℝ] ℍ) (ε C : ℝ) :=
  ∀ (Γ : Type) [Group Γ] [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
    (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
  ∀ (r : E → ℝ) (a : AM), Radius r → Punctured O τ r a →
  ∀ q : E → ℝ, MemLp q 2 vol → (∀ᵐ x ∂vol, size a x ≤ q x) →
  ∀ η : ℝ, 0 < η → η ≤ ε → lpNorm q 2 vol ≤ η →
  ∃ (V : E → ℍ) (M : E → ℝ),
    (∀ x ∈ K₁, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) ∧
    (∀ i x, star (ψ (τ i).val) * V (O i x) * ψ (τ i).val = V x) ∧
    MemLp M 6 vol ∧ lpNorm M 6 vol ≤ C * η ∧
    ∀ᵐ x ∂vol, ∀ v : E, ‖fderiv ℝ V x v - V x * ψ (a x v)‖ ≤ M x * ‖v‖

private theorem supply : ∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Supply ψ ε C := by
  obtain ⟨ρ,ψ,h,ε,C,hε,hC,hs⟩ := puncture_and_descent.{0}.1
  refine ⟨ρ,ψ,h,ε,C,hε,hC,?_⟩
  intro Γ _ _ O τ hO hτ r A hr ha
  exact hs Γ O τ hO hτ r A hr (Punctured.invariant ha) (Punctured.regular ha) (Punctured.bounded ha)

variable {K : Representative} {ν : ℕ} {ρ : ℍ →L[ℝ] Matrix2}
    {ψ : Matrix2 →L[ℝ] ℍ} {J : SmoothConnection K} {Γ : Type} [Group Γ]

private structure Large (ν : ℕ) (ψ : Matrix2 →L[ℝ] ℍ) (J : SmoothConnection K)
    (Γ : Type) [Group Γ] where
  F : Frame univ (readA ψ J)
  r : E → ℝ
  hr : Radius r
  dom : ∀ x, x ∈ (Frame.D F) ↔ ‖x‖ < 2 ∧ 0 < r x
  O : Γ → E ≃ₗᵢ[ℝ] E
  τ : Γ → SU2
  mult : ∀ i j x, O (i*j) x = O i (O j x)
  hol : ∀ i j, τ (i*j) = τ i * τ j
  rad : ∀ i x, r (O i x) = r x
  proj : ∀ i x, x ∈ (Frame.D F) → (Frame.π F) (O i x) = (Frame.π F) x
  deck : ∀ i x, x ∈ (Frame.D F) → (Frame.G F) (O i x) = ψ (τ i).val * (Frame.G F) x
  orbit : ∀ x ∈ (Frame.D F) ∩ U, ∀ y ∈ (Frame.D F) ∩ U, (Frame.π F) x = (Frame.π F) y → ∃ i, O i x = y
  C : ℝ
  nonneg : 0 ≤ C
  upper : Forward ν (Frame.π F) ((Frame.D F) ∩ U) C
  lower : Backward ν (Frame.π F) ((Frame.D F) ∩ U) C
  c : ℝ
  push : Measure.map (Frame.π F) vol ≤ ENNReal.ofReal c • μ K ν
  pull : (μ K ν).restrict ((Frame.π F) '' ((Frame.D F) ∩ U)) ≤ ENNReal.ofReal c • Measure.map (Frame.π F) vol

private def finiteOffset (ν : ℕ) (A J : SmoothConnection K) (D : Set (Complement K)) :=
  ∃ R : ℝ, ∀ p ∈ D, ‖formRows ν A p - formRows ν J p‖ ≤ R

private theorem finiteOffset.trans {A R J : SmoothConnection K} {D : Set (Complement K)}
    (h : finiteOffset ν A R univ) (h' : finiteOffset ν R J D) : finiteOffset ν A J D := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨a+b,fun p hp => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (formRows ν R p) _).trans
    (add_le_add (ha p trivial) (hb p hp))

namespace Large
variable (H : Large ν ψ J Γ)

private abbrev W := (Frame.D (Large.F H)) ∩ U
private abbrev region := (Frame.π (Large.F H)) '' H.W

private theorem op : IsOpen H.W := (Frame.op (Large.F H)).inter Metric.isOpen_ball

private theorem region_open : IsOpen H.region := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,hs,hr,hl⟩ := (Frame.inv (Large.F H)) x hx.1
  have he : s ((Frame.π (Large.F H)) x) = x := hl.eq_of_nhds
  have hw := (hs.continuousAt : Tendsto s _ _).eventually
    (H.op.mem_nhds (he.symm ▸ hx : s ((Frame.π (Large.F H)) x) ∈ H.W) :
      ∀ᶠ z in 𝓝 (s ((Frame.π (Large.F H)) x)), z ∈ H.W)
  filter_upwards [hw,hr] with p hp hp'
  exact ⟨s p,hp,hp'⟩

private theorem ae : ∀ᵐ x ∂vol, x ∈ H.W := by
  filter_upwards [Radius.ae (Large.hr H), ae_restrict_mem (μ := (volume : Measure E)) (s := U)
    Metric.isOpen_ball.measurableSet] with x hx hx'
  exact ⟨(H.dom x).2 ⟨by
    change x ∈ Metric.ball (0 : E) 1 at hx'
    rw [Metric.mem_ball,dist_zero_right] at hx'
    linarith,hx⟩,hx'⟩

private theorem projection : AEMeasurable (Frame.π (Large.F H)) vol := by
  have hc : ContinuousOn (Frame.π (Large.F H)) H.W :=
    fun x hx => ((Frame.smooth (Large.F H)) x hx.1).continuousAt.continuousWithinAt
  rw [← Measure.restrict_eq_self_of_ae_mem H.ae]
  exact hc.aemeasurable H.op.measurableSet

private theorem maps (i : Γ) : MapsTo (H.O i) (Frame.D (Large.F H)) (Frame.D (Large.F H)) := by
  intro x hx
  rw [H.dom,LinearIsometryEquiv.norm_map,H.rad]
  exact (H.dom _).mp hx

private def R (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) := ‖ρ‖ * ‖ψ‖ * unpackCost

private theorem R_nn : 0 ≤ R ρ ψ :=
  mul_nonneg (mul_nonneg ρ.opNorm_nonneg ψ.opNorm_nonneg) unpack_nn

private def factor (ρ : ℍ →L[ℝ] Matrix2) := 9 * H.C ^ 2 * R ρ ψ * cost 2 H.c + 1

private theorem factor_pos : 0 < H.factor ρ := by
  have h1 := R_nn (ρ := ρ) (ψ := ψ)
  have h2 := cost_nn 2 H.c
  unfold factor
  positivity

private theorem prepare (h : Read ρ ψ) (A : SmoothConnection K) (hA : finiteOffset ν A J H.region)
    (f : Lp Triples 2 (μ K ν)) (hf : ∀ᵐ p ∂μ K ν, f p = spatialRows ν A p) :
    ∃ (a : AM) (q : E → ℝ), Pulled ρ ψ A J H.F a ∧ Punctured H.O H.τ H.r a ∧
      MemLp q 2 vol ∧ (∀ᵐ x ∂vol, size a x ≤ q x) ∧ lpNorm q 2 vol ≤ H.factor ρ * ‖f‖ := by
  obtain ⟨a,hsm,hsu,hcoeff,hcurv,heqv,_,hcontrol⟩ := pulled_rows ρ ψ h A J H.F
  have ha : Pulled ρ ψ A J H.F a := Pulled.mk hsm hsu hcoeff hcurv
  obtain ⟨T,hT⟩ := hA
  have hb := hcontrol ν H.W inter_subset_left H.C H.nonneg H.upper
  have hc : Punctured H.O H.τ H.r a := by
    refine Punctured.mk H.rad ?_ ?_
    · intro x hx hx'
      have hD := (H.dom _).mpr ⟨hx,hx'⟩
      exact ⟨(hsm _ hD).of_le (by simp),hsu _ hD,
        fun i => heqv (H.O i) (H.τ i) (H.maps i)
          (H.proj i) (H.deck i) x hD⟩
    · refine ⟨3*H.C*R ρ ψ*T,?_⟩
      intro x hx hx'
      have hw : x ∈ H.W := ⟨(H.dom _).mpr ⟨by
        change x ∈ Metric.ball (0 : E) 1 at hx
        rw [Metric.mem_ball,dist_zero_right] at hx
        linarith,hx'⟩,hx⟩
      exact (hb _ hw).1.trans (mul_le_mul_of_nonneg_left (hT _ (mem_image_of_mem _ hw))
        (mul_nonneg (mul_nonneg (by norm_num) H.nonneg) R_nn))
  obtain ⟨hf',hp⟩ := pullNorm (by norm_num) (by norm_num) H.projection H.push
    (Lp.memLp f).norm
  let b := 9 * H.C ^ 2 * R ρ ψ
  have h0 : 0 ≤ b := mul_nonneg (by positivity) R_nn
  obtain ⟨hm,hn⟩ := mulNorm h0 hf'
  refine ⟨a,fun x => b * ‖f ((Frame.π (Large.F H)) x)‖,ha,hc,hm,?_,?_⟩
  · filter_upwards [H.ae,pullAE H.projection H.push hf] with x hx hx'
    change f ((Frame.π (Large.F H)) x) = spatialRows ν A ((Frame.π (Large.F H)) x) at hx'
    rw [hx']
    exact (hb _ hx).2
  · rw [lpNorm_norm (Lp.memLp f).aestronglyMeasurable] at hp
    have hfval : lpNorm f 2 (μ K ν) = ‖f‖ := (Lp.norm_def f).symm
    rw [hfval] at hp
    refine hn.trans_le ((mul_le_mul_of_nonneg_left hp h0).trans ?_)
    change b * (cost 2 H.c * ‖f‖) ≤ (b * cost 2 H.c + 1) * ‖f‖
    rw [← mul_assoc,add_mul,one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)

private theorem compare [Fintype Γ] (hν : 0 < (ν : ℝ)) (h : Read ρ ψ)
    {ε L : ℝ} (hs : Supply ψ ε L)
    (A : SmoothConnection K) (hA : finiteOffset ν A J H.region)
    (f : Lp Triples 2 (μ K ν)) (hf : ∀ᵐ p ∂μ K ν, f p = spatialRows ν A p)
    (h0 : 0 < ‖f‖) (h1 : H.factor ρ * ‖f‖ ≤ ε) :
    ∃ g : Complement K → ℍ, (∀ p ∈ H.region, Smooth g p ∧ ‖g p‖ = 1) ∧
      MemLp (major ν H.region ψ J A g) 6 (μ K ν) ∧
      lpNorm (major ν H.region ψ J A g) 6 (μ K ν) ≤
        cost 6 H.c * (3 * H.C * L) * H.factor ρ * ‖f‖ := by
  obtain ⟨a,q,ha,hc,hq,hqa,hq'⟩ := H.prepare h A hA f hf
  obtain ⟨V,M,hV,hd,hM,hn,hb⟩ := hs Γ H.O H.τ H.mult H.hol H.r a H.hr hc q hq hqa (H.factor ρ * ‖f‖)
    (mul_pos (H.factor_pos (ρ := ρ)) h0) h1 hq'
  obtain ⟨g,hg,he,_⟩ := puncture_and_descent.{0}.2 K univ (readA ψ J) Γ H.F H.W H.op inter_subset_left (fun i => ψ (H.τ i).val)
    (fun i => H.O i) H.orbit (fun i x hx => H.deck i x hx.1) V
    (fun x hx => hV x (Metric.ball_subset_closedBall hx.2)) hd
  obtain ⟨hm,ht⟩ := major_L6 hν h H.F a ha H.W H.op inter_subset_left H.region_open
    V (fun p hp => (hg p hp).1) he vol H.ae H.c H.C H.nonneg H.lower H.projection H.pull M hM hb
  refine ⟨g,hg,hm,ht.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) H.nonneg))
    (cost_nn 6 H.c)).trans_eq ?_
  ring

end Large

open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)

private def Ambient (V : Set (Complement K)) : Set UnitS3 := Subtype.val '' V

private def N : E →L[ℝ] KnotHolonomy.Family.KnotNormalTwoFrame.E2 := (ContinuousLinearMap.snd ℝ ℝ KnotHolonomy.Family.KnotNormalTwoFrame.E2).comp
  arclengthSpatialCoordinates.symm.toContinuousLinearMap

private structure AxisAt {J : SmoothConnection K} {Γ : Type} [Group Γ]
    (H : Large ν ψ J Γ) (T : UnitS3 → UnitS3) (q : UnitS3) where
  a : E
  axis : N a = 0
  U : E → UnitS3
  V : UnitS3 → E
  at_a : U a = q
  to_q : ContinuousAt U a
  left : ∀ᶠ x in 𝓝 a, N x ≠ 0 → x ∈ (Large.W H) ∧
    ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ U x ∧ U x ∉ range K ∧ ((Frame.π (Large.F H)) x).val = T (U x)
  right : ∀ᶠ p in 𝓝 q, p ∉ range K → V p ∈ (Large.W H) ∧
    ContMDiffAt (𝓡 3) 𝓘(ℝ,E) ∞ V p ∧ ((Frame.π (Large.F H)) (V p)).val = T p
  onto : ∀ s : ℝ, 0 < s →
    ∀ᶠ u in 𝓝 q, ∀ p : Complement K, p.val = u →
      ∃ y : E, ‖y - a‖ < s ∧ N y ≠ 0 ∧ (Frame.π (Large.F H)) y = p

section
variable {I : Type*} [Fintype I]
variable {P : Partition K I} {B : I → Raw K}
    {F : ∀ i, Frame (Partition.U P i) (B i)}

private structure WindowData (ν : ℕ) (R : I → Set (Complement K)) (w : Window F)
    (d : Room w) where
  left : MapsTo (Window.π w) (Room.D₀ d) (R (Window.i w))
  right : MapsTo (Window.π w) (Room.D₀ d) (R (Window.j w))
  C : ℝ
  nn : 0 ≤ C
  speed : Forward ν (Window.π w) (Room.D₀ d) C
  c : ℝ
  density : Measure.map (Window.π w) (Full.restrict (Room.D₀ d)) ≤ ENNReal.ofReal c • μ K ν

end

theorem measured_residual :
    ∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ ∧
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧
    (
      ∀ (Γ : Type) [Group Γ] [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
        (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
      ∀ (r : E → ℝ) (a : AM), Radius r → Punctured O τ r a →
      ∀ q : E → ℝ, MemLp q 2 ((volume : Measure E).restrict U) → (∀ᵐ x ∂((volume : Measure E).restrict U), size a x ≤ q x) →
      ∀ η : ℝ, 0 < η → η ≤ ε → lpNorm q 2 ((volume : Measure E).restrict U) ≤ η →
      ∃ (V : E → ℍ) (M : E → ℝ),
        (∀ x ∈ K₁, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) ∧
        (∀ i x, star (ψ (τ i).val) * V (O i x) * ψ (τ i).val = V x) ∧
        MemLp M 6 ((volume : Measure E).restrict U) ∧ lpNorm M 6 ((volume : Measure E).restrict U) ≤ L * η ∧
        ∀ᵐ x ∂((volume : Measure E).restrict U), ∀ v : E, ‖fderiv ℝ V x v - V x * ψ (a x v)‖ ≤ M x * ‖v‖) ∧
    ∀ (K : Representative) (ν : ℕ) (J : SmoothConnection K)
      (Γ : Type) [Group Γ] [Fintype Γ] (F : Frame univ (readA ψ J))
      (r : E → ℝ), Radius r → (∀ x, x ∈ (Frame.D F) ↔ ‖x‖ < 2 ∧ 0 < r x) →
    ∀ (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
      (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
      (∀ i x, r (O i x) = r x) →
      (∀ i x, x ∈ (Frame.D F) → (Frame.π F) (O i x) = (Frame.π F) x) →
      (∀ i x, x ∈ (Frame.D F) → (Frame.G F) (O i x) = ψ (τ i).val * (Frame.G F) x) →
      (∀ x ∈ (Frame.D F) ∩ U, ∀ y ∈ (Frame.D F) ∩ U, (Frame.π F) x = (Frame.π F) y → ∃ i, O i x = y) →
    ∀ C : ℝ, 0 ≤ C → Forward ν (Frame.π F) ((Frame.D F) ∩ U) C → Backward ν (Frame.π F) ((Frame.D F) ∩ U) C →
    ∀ c : ℝ, Measure.map (Frame.π F) ((volume : Measure E).restrict U) ≤ ENNReal.ofReal c • μ K ν →
      (μ K ν).restrict ((Frame.π F) '' ((Frame.D F) ∩ U)) ≤
        ENNReal.ofReal c • Measure.map (Frame.π F) ((volume : Measure E).restrict U) →
    0 < (ν : ℝ) →
    let domain := (Frame.π F) '' ((Frame.D F) ∩ U)
    let cost := fun p : ℝ≥0∞ => ((ENNReal.ofReal c) ^ (1 / p).toReal).toReal
    let scale := 9 * C ^ 2 * (‖ρ‖ * ‖ψ‖ * unpackCost) * cost 2 + 1
    ∀ A : SmoothConnection K, (∃ B : ℝ, ∀ p ∈ domain, ‖formRows ν A p - formRows ν J p‖ ≤ B) →
    ∀ f : Lp Triples 2 (μ K ν), (∀ᵐ p ∂μ K ν, f p = spatialRows ν A p) →
    0 < ‖f‖ → scale * ‖f‖ ≤ ε →
    ∃ g : Complement K → ℍ, (∀ p ∈ domain, Smooth g p ∧ ‖g p‖ = 1) ∧
      let M := domain.indicator (fun p => ∑ i, ‖δ (readA ψ J) (readA ψ A) g p (row ν p i)‖)
      MemLp M 6 (μ K ν) ∧ lpNorm M 6 (μ K ν) ≤ cost 6 * (3 * C * L) * scale * ‖f‖ := by
  obtain ⟨ρ,ψ,h,ε,L,hε,hL,hs⟩ := supply
  refine ⟨ρ,ψ,h,ε,L,hε,hL,hs,?_⟩
  intro K ν J Γ _ _ F r hr dom O τ mult hol rad proj deck orbit C hC upper lower c push pull hν
  let H : Large ν ψ J Γ :=
    ⟨F,r,hr,dom,O,τ,mult,hol,rad,proj,deck,orbit,C,hC,upper,lower,c,push,pull⟩
  intro domain cost scale A hA f hf h0 h1
  exact H.compare hν h hs A hA f hf h0 h1

private theorem checkedExpected :
  ∃ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ ∧
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧
    (
      ∀ (Γ : Type) [Group Γ] [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
        (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
      ∀ (r : E → ℝ) (a : AM), Radius r → Punctured O τ r a →
      ∀ q : E → ℝ, MemLp q 2 ((volume : Measure E).restrict U) → (∀ᵐ x ∂((volume : Measure E).restrict U), size a x ≤ q x) →
      ∀ η : ℝ, 0 < η → η ≤ ε → lpNorm q 2 ((volume : Measure E).restrict U) ≤ η →
      ∃ (V : E → ℍ) (M : E → ℝ),
        (∀ x ∈ K₁, ContDiffAt ℝ ∞ V x ∧ ‖V x‖ = 1) ∧
        (∀ i x, star (ψ (τ i).val) * V (O i x) * ψ (τ i).val = V x) ∧
        MemLp M 6 ((volume : Measure E).restrict U) ∧ lpNorm M 6 ((volume : Measure E).restrict U) ≤ L * η ∧
        ∀ᵐ x ∂((volume : Measure E).restrict U), ∀ v : E, ‖fderiv ℝ V x v - V x * ψ (a x v)‖ ≤ M x * ‖v‖) ∧
    ∀ (K : Representative) (ν : ℕ) (J : SmoothConnection K)
      (Γ : Type) [Group Γ] [Fintype Γ] (F : Frame univ (readA ψ J))
      (r : E → ℝ), Radius r → (∀ x, x ∈ (Frame.D F) ↔ ‖x‖ < 2 ∧ 0 < r x) →
    ∀ (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2),
      (∀ i j x, O (i*j) x = O i (O j x)) → (∀ i j, τ (i*j) = τ i * τ j) →
      (∀ i x, r (O i x) = r x) →
      (∀ i x, x ∈ (Frame.D F) → (Frame.π F) (O i x) = (Frame.π F) x) →
      (∀ i x, x ∈ (Frame.D F) → (Frame.G F) (O i x) = ψ (τ i).val * (Frame.G F) x) →
      (∀ x ∈ (Frame.D F) ∩ U, ∀ y ∈ (Frame.D F) ∩ U, (Frame.π F) x = (Frame.π F) y → ∃ i, O i x = y) →
    ∀ C : ℝ, 0 ≤ C → Forward ν (Frame.π F) ((Frame.D F) ∩ U) C → Backward ν (Frame.π F) ((Frame.D F) ∩ U) C →
    ∀ c : ℝ, Measure.map (Frame.π F) ((volume : Measure E).restrict U) ≤ ENNReal.ofReal c • μ K ν →
      (μ K ν).restrict ((Frame.π F) '' ((Frame.D F) ∩ U)) ≤
        ENNReal.ofReal c • Measure.map (Frame.π F) ((volume : Measure E).restrict U) →
    0 < (ν : ℝ) →
    let domain := (Frame.π F) '' ((Frame.D F) ∩ U)
    let cost := fun p : ℝ≥0∞ => ((ENNReal.ofReal c) ^ (1 / p).toReal).toReal
    let scale := 9 * C ^ 2 * (‖ρ‖ * ‖ψ‖ * unpackCost) * cost 2 + 1
    ∀ A : SmoothConnection K, (∃ B : ℝ, ∀ p ∈ domain, ‖formRows ν A p - formRows ν J p‖ ≤ B) →
    ∀ f : Lp Triples 2 (μ K ν), (∀ᵐ p ∂μ K ν, f p = spatialRows ν A p) →
    0 < ‖f‖ → scale * ‖f‖ ≤ ε →
    ∃ g : Complement K → ℍ, (∀ p ∈ domain, Smooth g p ∧ ‖g p‖ = 1) ∧
      let M := domain.indicator (fun p => ∑ i, ‖δ (readA ψ J) (readA ψ A) g p (row ν p i)‖)
      MemLp M 6 (μ K ν) ∧ lpNorm M 6 (μ K ν) ≤ cost 6 * (3 * C * L) * scale * ‖f‖ := measured_residual

end KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
