import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeWeightedRawSobolevPair
import KnotHolonomy.ProofExecution20261113.S4NativeChartSupportedRawEnergy
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCoordinateCutoffApproximation

noncomputable section

open scoped _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeLocalCutoffGraphLimit

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open scoped Filter

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev volume4 : Measure E4 := volume
private abbrev volumeS := S4RoundVolume.roundVolume
private abbrev ChartL2 := Lp Coordinates 2 volume4
private abbrev X (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B361:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem cutoff_support_pullback (ψ : S4 → ℝ) (c : Bool) :
    tsupport (fun x : E4 => ψ (sphereMap c x)) ⊆ sphereMap c ⁻¹' tsupport ψ := by
  have hClosed : IsClosed (tsupport ψ) := isClosed_closure
  exact closure_minimal (fun _ hx => subset_closure hx)
    (hClosed.preimage (sphereMap_smooth c ∞).continuous)

private theorem tendsto_norm_of_sq_tendsto {β H : Type*} [NormedAddCommGroup H]
    {l : Filter β} {f : β → H}
    (h : Tendsto (fun n => ‖f n‖ ^ 2) l (𝓝 (0 : ℝ))) :
    Tendsto (fun n => ‖f n‖) l (𝓝 (0 : ℝ)) := by
  have hSqrt := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hSqrt

private theorem section_limit_of_bound {H : Type*} [NormedAddCommGroup H]
    {s : ℕ → H} {s₀ : H} {Z : ℕ → ChartL2} {z₀ : ChartL2}
    (hZ : Tendsto Z atTop (𝓝 z₀))
    (hBound : ∀ n : ℕ, ‖s n - s₀‖ ^ 2 ≤ 16 * ‖Z n - z₀‖ ^ 2) :
    Tendsto s atTop (𝓝 s₀) := by
  have hSq : Tendsto (fun n : ℕ => 16 * ‖Z n - z₀‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := (16 : ℝ))).mul ((hZ.sub (tendsto_const_nhds (x := z₀))).norm.pow 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_norm_of_sq_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSq
    (fun n => sq_nonneg _) hBound

private theorem jet_limit_of_bound {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {j : ℕ → H} {W : Fin 4 → ℕ → ChartL2} {W₀ : Fin 4 → ChartL2}
    (hW : ∀ i : Fin 4, Tendsto (W i) atTop (𝓝 (W₀ i)))
    (hBound : ∀ m n : ℕ, ‖j m - j n‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖W i m - W i n‖ ^ 2) :
    ∃ j₀ : H, Tendsto j atTop (𝓝 j₀) := by
  have hFst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hSnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hTerm (i : Fin 4) : Tendsto (fun p : ℕ × ℕ => ‖W i p.1 - W i p.2‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hW i).comp hFst).sub ((hW i).comp hSnd)).norm.pow 2
  have hSum : Tendsto (fun p : ℕ × ℕ => ∑ i : Fin 4, ‖W i p.1 - W i p.2‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => hTerm i))
  have hSq : Tendsto (fun p : ℕ × ℕ => 4 * ∑ i : Fin 4, ‖W i p.1 - W i p.2‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul hSum
  have hDiff : Tendsto (fun p : ℕ × ℕ => ‖j p.1 - j p.2‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSq
      (fun _ => sq_nonneg _) (fun p => hBound p.1 p.2)
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [dist_eq_norm] using tendsto_norm_of_sq_tendsto hDiff

run_cmd recordBoundary "ACTUAL_SECTION_AND_COMPLETE_JET_LIMIT_END"

section Raw

variable {V : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]

private abbrev Sec (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] :=
  Quotient (roundL2SectionSetoid V)

private abbrev Jet (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)]
    [∀ p, NormedSpace ℝ (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V] :=
  Quotient (roundJetSetoid V TensorModel)

private abbrev qS (s : RoundL2Raw V) : Sec V := Quotient.mk (roundL2SectionSetoid V) s
private abbrev qJ (j : RoundJetRaw V TensorModel) : Jet V := Quotient.mk (roundJetSetoid V TensorModel) j

private def coordinateLinear
    (column : Column → (p : S4) → V p) (p : S4) : V p →ₗ[ℝ] Coordinates :=
  ((WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun k : Column => (innerSL ℂ (column k p)).toLinearMap))).restrictScalars ℝ

private abbrev NativeAffine (V : S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V] : Prop :=
  ∀ (α β : S4 → ℝ), Continuous α → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β →
    ∀ (s t : RoundL2Raw V) (j k : RoundJetRaw V TensorModel),
      ∃ (r : RoundL2Raw V) (l : RoundJetRaw V TensorModel),
        (∀ p : S4, r.1 p = t.1 p + α p • s.1 p) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          l.1 p v = k.1 p v + α p • j.1 p v + mvfderiv (𝓡 4) β p v • s.1 p)

private abbrev SectionEnergy (U : Set S4) (c : Bool) (coord : (p : S4) → V p →ₗ[ℝ] Coordinates) : Prop :=
  ∀ (r : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
    (∀ p : S4, p ∉ U → r.1 p = 0 ∧ j.1 p = 0) →
    ∀ (z : ChartL2) (w : Fin 4 → ChartL2),
      (∀ᵐ x : E4 ∂volume4,
        coord (sphereMap c x) (r.1 (sphereMap c x)) = z x ∧
        ∀ i : Fin 4, coord (sphereMap c x) (j.1 (sphereMap c x) (nativeTangent c x (basis i))) = w i x) →
      (∫ p : S4, ‖r.1 p‖ ^ 2 ∂volumeS) ≤ 16 * ‖z‖ ^ 2

omit [∀ p : S4, IsScalarTower ℝ ℂ (V p)] in
private theorem cutoff_section_limit [gSec : NormedAddCommGroup (Sec V)] [NormedSpace ℂ (Sec V)]
    (hAdd : ∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V, qS a = qS r + qS t ∧
      ∀ᵐ p ∂volumeS, a.1 p = r.1 p + t.1 p)
    (hScale : ∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V, qS a = b • qS r ∧
      ∀ᵐ p ∂volumeS, a.1 p = b • r.1 p)
    (hNorm : ∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂volumeS)
    (sZero : RoundL2Raw V) (jZero : RoundJetRaw V TensorModel)
    (hsZero : ∀ p : S4, sZero.1 p = 0) (hjZero : ∀ p : S4, jZero.1 p = 0)
    (hAffine : NativeAffine V) {U : Set S4} {c : Bool}
    {coord : (p : S4) → V p →ₗ[ℝ] Coordinates} (hEnergy : SectionEnergy U c coord)
    (s : RoundL2Raw V) (sn : ℕ → RoundL2Raw V)
    {ψ : S4 → ℝ} (hψ : Continuous ψ) (hψU : tsupport ψ ⊆ U)
    (hSnOut : ∀ (n : ℕ) (p : S4), p ∉ tsupport ψ → (sn n).1 p = 0)
    {z : E4 → Coordinates}
    (hzVal : ∀ x : E4, z x = (ψ (sphereMap c x) ^ 2) • coord (sphereMap c x) (s.1 (sphereMap c x)))
    (hz : MemLp z 2 volume4) {Z : ℕ → ChartL2} (hZ : Tendsto Z atTop (𝓝 (hz.toLp z)))
    (hRead : ∀ n : ℕ, ∀ᵐ x : E4 ∂volume4,
      coord (sphereMap c x) ((sn n).1 (sphereMap c x)) = Z n x) :
    letI : TopologicalSpace (Sec V) := gSec.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∃ s₀ : RoundL2Raw V, (∀ p : S4, s₀.1 p = (ψ p ^ 2) • s.1 p) ∧
      Tendsto (fun n : ℕ => qS (sn n)) atTop (𝓝 (qS s₀)) := by
  letI : TopologicalSpace (Sec V) := gSec.toMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨s₀, _, hs₀, _⟩ :=
    hAffine (fun p => ψ p ^ 2) (fun _ => 0) (hψ.pow 2) contMDiff_const s sZero jZero jZero
  have hs₀Val (p : S4) : s₀.1 p = (ψ p ^ 2) • s.1 p := by rw [hs₀, hsZero, zero_add]
  refine ⟨s₀, hs₀Val, section_limit_of_bound hZ ?_⟩
  intro n
  obtain ⟨r, _, hr, _⟩ :=
    hAffine (fun _ => -1) (fun _ => 0) continuous_const contMDiff_const s₀ (sn n) jZero jZero
  have hrVal (p : S4) : r.1 p = (sn n).1 p - s₀.1 p := by
    simpa only [neg_one_smul, sub_eq_add_neg] using hr p
  have hOutside (p : S4) (hp : p ∉ U) : r.1 p = 0 ∧ jZero.1 p = 0 := by
    have hp' : p ∉ tsupport ψ := fun h => hp (hψU h)
    have hZero : ψ p = 0 := image_eq_zero_of_notMem_tsupport hp'
    refine ⟨?_, hjZero p⟩
    simp only [hrVal, hSnOut n p hp', hs₀Val, hZero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_smul, sub_zero]
  have hCoord₀ (x : E4) : coord (sphereMap c x) (s₀.1 (sphereMap c x)) = z x := by
    rw [hs₀Val, map_smul, hzVal]
  have hL2Zero : ∀ᵐ x : E4 ∂volume4, (0 : ChartL2) x = (0 : Coordinates) := Lp.coeFn_zero Coordinates 2 volume4
  have hTransport : ∀ᵐ x : E4 ∂volume4,
      coord (sphereMap c x) (r.1 (sphereMap c x)) = (Z n - hz.toLp z) x ∧
      ∀ i : Fin 4,
        coord (sphereMap c x) (jZero.1 (sphereMap c x) (nativeTangent c x (basis i))) = (0 : ChartL2) x := by
    filter_upwards [hRead n, hz.coeFn_toLp, Lp.coeFn_sub (Z n) (hz.toLp z), hL2Zero]
      with x hSn hZ0 hSub hZero
    constructor
    · change (Z n - hz.toLp z) x = Z n x - hz.toLp z x at hSub
      rw [hrVal, map_sub, hSn, hCoord₀, hSub, hZ0]
    · intro i
      simp only [hjZero, _root_.zero_apply, map_zero, hZero]
  obtain ⟨b, hb, hbVal⟩ := hScale (-1) s₀
  obtain ⟨a, ha, haVal⟩ := hAdd (sn n) b
  have hQuot : qS r = qS (sn n) - qS s₀ := by
    have hEq : qS r = qS a := by
      apply Quotient.sound
      change ∀ᵐ p ∂volumeS, r.1 p = a.1 p
      filter_upwards [haVal, hbVal] with p hp hpb
      rw [hrVal, hp, hpb, neg_one_smul, sub_eq_add_neg]
    rw [hEq, ha, hb, neg_one_smul, sub_eq_add_neg]
  rw [← hQuot, hNorm]
  exact hEnergy r jZero hOutside (Z n - hz.toLp z) (fun _ => 0) hTransport

omit [∀ p : S4, IsScalarTower ℝ ℂ (V p)] in
private theorem quotient_jet_difference_energy
    [NormedAddCommGroup (Jet V)] [NormedSpace ℂ (Jet V)]
    (hAdd : ∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
      qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂volumeS, ∀ v : TangentSpace (𝓡 4) p,
        a.1 p v = r.1 p v + t.1 p v)
    (hScale : ∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
      qJ a = b • qJ r ∧ ∀ᵐ p ∂volumeS, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v)
    (hNorm : ∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
      ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂volumeS)
    (r t : RoundJetRaw V TensorModel) :
    ‖qJ r - qJ t‖ ^ 2 =
      ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i) - t.1 p (X p i)‖ ^ 2 ∂volumeS := by
  obtain ⟨b, hb, hbVal⟩ := hScale (-1) t
  obtain ⟨a, ha, haVal⟩ := hAdd r b
  have hQuot : qJ a = qJ r - qJ t := by rw [ha, hb, neg_one_smul, sub_eq_add_neg]
  rw [← hQuot, hNorm]
  apply integral_congr_ae
  filter_upwards [haVal, hbVal] with p hp hpb
  apply Finset.sum_congr rfl
  intro i _
  rw [hp (X p i), hpb (X p i), neg_one_smul, sub_eq_add_neg]

end Raw

run_cmd recordBoundary "ACTUAL_RAW_SECTION_AND_QUOTIENT_DIFFERENCE_ENERGY_END"

theorem twistedPlus_native_local_cutoff_closed_graph_limit :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let V := TwistedPlus E;
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    let μS := S4RoundVolume.roundVolume;
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet] [CompleteSpace Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (N : ℕ),
      let Ambient := EuclideanSpace ℂ (Fin N);
      ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] Ambient) (J : (p : S4) → Ambient →ₗ[ℂ] V p),
      (∀ (p : S4) (z : V p), J p (I p z) = z) →
      Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
      Continuous (fun y : S4 × Ambient => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      let qS := fun s : RoundL2Raw V => Quotient.mk (roundL2SectionSetoid V) s;
      let qJ := fun j : RoundJetRaw V TensorModel => Quotient.mk (roundJetSetoid V TensorModel) j;
      (∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
        qS a = qS r + qS t ∧ ∀ᵐ p ∂μS, a.1 p = r.1 p + t.1 p) →
      (∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V,
        qS a = b • qS r ∧ ∀ᵐ p ∂μS, a.1 p = b • r.1 p) →
      (∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μS) →
      (∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
        qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p,
          a.1 p v = r.1 p v + t.1 p v) →
      (∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
        qJ a = b • qJ r ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v) →
      (∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂μS) →
      ∀ (a b : S4) (c : Bool),
      let U := S4LocalTwistedCharts.plusBase E a b;
      let column := fun (j : Fin 2 × Fin 2) (p : S4) =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
          (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
      let coord := fun (p : S4) (v : V p) =>
        (WithLp.toLp 2 (fun j : Fin 2 × Fin 2 => inner ℂ (column j p) v) : C);
      ∀ (O : Set E4), IsOpen O → O ⊆ sphereMap c ⁻¹' U →
        ∀ (s : RoundL2Raw V) (w : Fin 4 → E4 → C),
          let f := fun x : E4 => coord (sphereMap c x) (s.1 (sphereMap c x));
          (∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
            MemLp f 2 (μ.restrict K) ∧ MemLp (w i) 2 (μ.restrict K)) →
          (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μ ∧
            Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μ ∧
            (∫ x : E4, inner ℂ (w i x) (φ x) ∂μ) =
              -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μ)) →
          ∀ (ψ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
            tsupport ψ ⊆ sphereMap c '' O →
            HasCompactSupport (fun x : E4 => ψ (sphereMap c x)) →
            tsupport (fun x : E4 => ψ (sphereMap c x)) ⊆ O →
            ∃ (s₀ : RoundL2Raw V) (j₀ : Jet) (σ : ℕ → (p : S4) → V p)
              (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
              (∀ p : S4, s₀.1 p = (ψ p ^ 2) • s.1 p) ∧
              (∀ n : ℕ,
                ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                  (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
                (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p) ∧
                (∀ p : S4, p ∉ tsupport ψ → σ n p = 0 ∧ D (σ n) p = 0)) ∧
              Tendsto (fun n : ℕ => (qS (sₙ n), qJ (jₙ n))) atTop (𝓝 (qS s₀, j₀)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric V D C μ μS Sec Jet gS gJ instS instJ instComplete
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro N Ambient I J hJI hI hJ X projectSection projectJet hSAdd hSScale hSNorm hJAdd hJScale hJNorm
    a b c U column coord O hO hOU s w f hLocal hWeak ψ hψ hψSupp hCompact hPullback
  let χ (x : E4) : ℝ := ψ (sphereMap c x)
  have hχ : ContDiff ℝ ∞ χ := (hψ.comp (sphereMap_smooth c ∞)).contDiff
  obtain ⟨hz, hv, σ, sn, jn, Z, W, hApprox, hZ, hW, hPair⟩ :=
    S4NativeWeakCoordinateCutoffApproximation.twistedPlus_native_weak_coordinate_cutoff_approximation
      E A hA hComplex hMetric a b c O hO hOU f w hLocal hWeak χ hχ hCompact hPullback
  let z (x : E4) : C := (χ x ^ 2) • f x
  have hψU : tsupport ψ ⊆ U := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hψSupp hp
    exact hOU hx
  have hSupp : sphereMap c '' tsupport χ ⊆ tsupport ψ := by
    rintro p ⟨x, hx, rfl⟩
    exact cutoff_support_pullback ψ c hx
  have hOutside (n : ℕ) (p : S4) (hp : p ∉ tsupport ψ) : σ n p = 0 ∧ D (σ n) p = 0 :=
    (hApprox n).2.2.1 p (fun hm => hp (hSupp hm))
  have hSnOutside (n : ℕ) (p : S4) (hp : p ∉ tsupport ψ) : (sn n).1 p = 0 :=
    ((hApprox n).2.1 p).1.trans (hOutside n p hp).1
  have hSmoothZero : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p ((0 : (q : S4) → V q) p)) :=
    Bundle.contMDiff_zeroSection ℝ V
  obtain ⟨sZero, jZero, hSZero, hJZero⟩ :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex).1 0 hSmoothZero
  have hJZero' (p : S4) : jZero.1 p = 0 := (hJZero p).trans (congrFun D.zero p)
  have hAffine : NativeAffine V :=
    S4NativeWeightedRawSobolevPair.exists_affine_weighted_native_raw_sobolev_pair V N I J hJI hI hJ
  let coordL (p : S4) : V p →ₗ[ℝ] Coordinates := coordinateLinear column p
  have hEnergy : SectionEnergy (V := TwistedPlus E) U c coordL := by
    intro r j hOut z w hRead
    exact (S4NativeChartSupportedRawEnergy.twistedPlus_chart_supported_native_raw_energy
      E a b c r j hOut z w hRead).2.2.1
  have hRead (n : ℕ) : ∀ᵐ x : E4 ∂volume4,
      coordL (sphereMap c x) ((sn n).1 (sphereMap c x)) = Z n x :=
    ((hApprox n).2.2.2).mono (fun _ h => h.1)
  obtain ⟨s₀, hs₀, hS⟩ := cutoff_section_limit (V := TwistedPlus E) hSAdd hSScale hSNorm sZero jZero hSZero
    hJZero' hAffine hEnergy s sn hψ.continuous hψU hSnOutside
    (z := z) (fun _ => rfl) hz hZ hRead
  have hJetBound (m n : ℕ) :
      ‖projectJet (jn m) - projectJet (jn n)‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖W i m - W i n‖ ^ 2 := by
    change ‖qJ (jn m) - qJ (jn n)‖ ^ 2 ≤ _
    rw [quotient_jet_difference_energy hJAdd hJScale hJNorm]
    exact (hPair m n).2
  obtain ⟨j₀, hj₀⟩ := jet_limit_of_bound hW hJetBound
  refine ⟨s₀, j₀, σ, sn, jn, hs₀, ?_, hS.prodMk_nhds hj₀⟩
  exact fun n => ⟨(hApprox n).1, (hApprox n).2.1, hOutside n⟩

run_cmd recordBoundary "ACTUAL_NATIVE_PLUS_LOCAL_GRAPH_LIMIT_END"

theorem twistedMinus_native_local_cutoff_closed_graph_limit :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let V := TwistedMinus E;
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    let μS := S4RoundVolume.roundVolume;
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet] [CompleteSpace Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (N : ℕ),
      let Ambient := EuclideanSpace ℂ (Fin N);
      ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] Ambient) (J : (p : S4) → Ambient →ₗ[ℂ] V p),
      (∀ (p : S4) (z : V p), J p (I p z) = z) →
      Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
      Continuous (fun y : S4 × Ambient => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      let qS := fun s : RoundL2Raw V => Quotient.mk (roundL2SectionSetoid V) s;
      let qJ := fun j : RoundJetRaw V TensorModel => Quotient.mk (roundJetSetoid V TensorModel) j;
      (∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
        qS a = qS r + qS t ∧ ∀ᵐ p ∂μS, a.1 p = r.1 p + t.1 p) →
      (∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V,
        qS a = b • qS r ∧ ∀ᵐ p ∂μS, a.1 p = b • r.1 p) →
      (∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μS) →
      (∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
        qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p,
          a.1 p v = r.1 p v + t.1 p v) →
      (∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
        qJ a = b • qJ r ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v) →
      (∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂μS) →
      ∀ (a b : S4) (c : Bool),
      let U := S4LocalTwistedCharts.minusBase E a b;
      let column := fun (j : Fin 2 × Fin 2) (p : S4) =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
          (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
      let coord := fun (p : S4) (v : V p) =>
        (WithLp.toLp 2 (fun j : Fin 2 × Fin 2 => inner ℂ (column j p) v) : C);
      ∀ (O : Set E4), IsOpen O → O ⊆ sphereMap c ⁻¹' U →
        ∀ (s : RoundL2Raw V) (w : Fin 4 → E4 → C),
          let f := fun x : E4 => coord (sphereMap c x) (s.1 (sphereMap c x));
          (∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
            MemLp f 2 (μ.restrict K) ∧ MemLp (w i) 2 (μ.restrict K)) →
          (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μ ∧
            Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μ ∧
            (∫ x : E4, inner ℂ (w i x) (φ x) ∂μ) =
              -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μ)) →
          ∀ (ψ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
            tsupport ψ ⊆ sphereMap c '' O →
            HasCompactSupport (fun x : E4 => ψ (sphereMap c x)) →
            tsupport (fun x : E4 => ψ (sphereMap c x)) ⊆ O →
            ∃ (s₀ : RoundL2Raw V) (j₀ : Jet) (σ : ℕ → (p : S4) → V p)
              (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
              (∀ p : S4, s₀.1 p = (ψ p ^ 2) • s.1 p) ∧
              (∀ n : ℕ,
                ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                  (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
                (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p) ∧
                (∀ p : S4, p ∉ tsupport ψ → σ n p = 0 ∧ D (σ n) p = 0)) ∧
              Tendsto (fun n : ℕ => (qS (sₙ n), qJ (jₙ n))) atTop (𝓝 (qS s₀, j₀)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric V D C μ μS Sec Jet gS gJ instS instJ instComplete
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro N Ambient I J hJI hI hJ X projectSection projectJet hSAdd hSScale hSNorm hJAdd hJScale hJNorm
    a b c U column coord O hO hOU s w f hLocal hWeak ψ hψ hψSupp hCompact hPullback
  let χ (x : E4) : ℝ := ψ (sphereMap c x)
  have hχ : ContDiff ℝ ∞ χ := (hψ.comp (sphereMap_smooth c ∞)).contDiff
  obtain ⟨hz, hv, σ, sn, jn, Z, W, hApprox, hZ, hW, hPair⟩ :=
    S4NativeWeakCoordinateCutoffApproximation.twistedMinus_native_weak_coordinate_cutoff_approximation
      E A hA hComplex hMetric a b c O hO hOU f w hLocal hWeak χ hχ hCompact hPullback
  let z (x : E4) : C := (χ x ^ 2) • f x
  have hψU : tsupport ψ ⊆ U := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hψSupp hp
    exact hOU hx
  have hSupp : sphereMap c '' tsupport χ ⊆ tsupport ψ := by
    rintro p ⟨x, hx, rfl⟩
    exact cutoff_support_pullback ψ c hx
  have hOutside (n : ℕ) (p : S4) (hp : p ∉ tsupport ψ) : σ n p = 0 ∧ D (σ n) p = 0 :=
    (hApprox n).2.2.1 p (fun hm => hp (hSupp hm))
  have hSnOutside (n : ℕ) (p : S4) (hp : p ∉ tsupport ψ) : (sn n).1 p = 0 :=
    ((hApprox n).2.1 p).1.trans (hOutside n p hp).1
  have hSmoothZero : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p ((0 : (q : S4) → V q) p)) :=
    Bundle.contMDiff_zeroSection ℝ V
  obtain ⟨sZero, jZero, hSZero, hJZero⟩ :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex).2 0 hSmoothZero
  have hJZero' (p : S4) : jZero.1 p = 0 := (hJZero p).trans (congrFun D.zero p)
  have hAffine : NativeAffine V :=
    S4NativeWeightedRawSobolevPair.exists_affine_weighted_native_raw_sobolev_pair V N I J hJI hI hJ
  let coordL (p : S4) : V p →ₗ[ℝ] Coordinates := coordinateLinear column p
  have hEnergy : SectionEnergy (V := TwistedMinus E) U c coordL := by
    intro r j hOut z w hRead
    exact (S4NativeChartSupportedRawEnergy.twistedMinus_chart_supported_native_raw_energy
      E a b c r j hOut z w hRead).2.2.1
  have hRead (n : ℕ) : ∀ᵐ x : E4 ∂volume4,
      coordL (sphereMap c x) ((sn n).1 (sphereMap c x)) = Z n x :=
    ((hApprox n).2.2.2).mono (fun _ h => h.1)
  obtain ⟨s₀, hs₀, hS⟩ := cutoff_section_limit (V := TwistedMinus E) hSAdd hSScale hSNorm sZero jZero hSZero
    hJZero' hAffine hEnergy s sn hψ.continuous hψU hSnOutside
    (z := z) (fun _ => rfl) hz hZ hRead
  have hJetBound (m n : ℕ) :
      ‖projectJet (jn m) - projectJet (jn n)‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖W i m - W i n‖ ^ 2 := by
    change ‖qJ (jn m) - qJ (jn n)‖ ^ 2 ≤ _
    rw [quotient_jet_difference_energy hJAdd hJScale hJNorm]
    exact (hPair m n).2
  obtain ⟨j₀, hj₀⟩ := jet_limit_of_bound hW hJetBound
  refine ⟨s₀, j₀, σ, sn, jn, hs₀, ?_, hS.prodMk_nhds hj₀⟩
  exact fun n => ⟨(hApprox n).1, (hApprox n).2.1, hOutside n⟩

run_cmd recordBoundary "ACTUAL_NATIVE_MINUS_LOCAL_GRAPH_LIMIT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeLocalCutoffGraphLimit
