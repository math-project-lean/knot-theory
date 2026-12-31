import KnotHolonomy.ProofExecution20261113.S4SameChiralCoordinateRangeAndNativeReturn
import KnotHolonomy.ProofExecution20261113.S4SameActualRoundVolterraOperatorActions
import KnotHolonomy.ProofExecution20261113.S4NativeParametrixStrongZeroAndResidualExtension
import KnotHolonomy.ProofExecution20261113.S4ActualProjectedColumnSpectralDuhamel
import KnotHolonomy.ProofExecution20261113.S4StrongActionVolterraCancellation
import KnotHolonomy.ProofExecution20261113.S4SameSpectralDuhamelAndKernelUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualPointwiseSpectralVolterraHeatIdentification

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B681:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9985cf4777a8_B681_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B681" then
    IO.FS.withFile "B681_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private abbrev band : Set ℝ := Ioc 0 1
private abbrev timeMeasure (t : ℝ) : Measure ℝ := volume.restrict (Ioo 0 t)
private abbrev Action (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  ℝ → H →L[ℂ] H

section Transport

variable {H L : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  (J : H →ₗᵢ[ℂ] L) (Ret : L →L[ℂ] H)

private abbrev restrictAction (A : Action L) : Action H :=
  fun t => Ret.comp ((A t).comp J.toContinuousLinearMap)

private theorem restrictAction_continuousOn (A : Action L) (hA : ContinuousOn A band) :
    ContinuousOn (restrictAction J Ret A) band :=
  continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)

private theorem restrict_ordered_convolution [CompleteSpace L] [CompleteSpace H]
    (A B : Action L) (hB : ∀ s ∈ band, ∀ x : H,
      J (restrictAction J Ret B s x) = B s (J x))
    (t : ℝ) (ht : t ∈ band) (x : H)
    (hInt : Integrable (fun s : ℝ => A (t-s) (B s (J x))) (timeMeasure t)) :
    Integrable (fun s : ℝ => restrictAction J Ret A (t-s) (restrictAction J Ret B s x))
      (timeMeasure t) ∧
    (∫ s, restrictAction J Ret A (t-s) (restrictAction J Ret B s x) ∂(timeMeasure t)) =
      Ret (∫ s, A (t-s) (B s (J x)) ∂(timeMeasure t)) := by
  have hEq : (fun s : ℝ => restrictAction J Ret A (t-s) (restrictAction J Ret B s x))
      =ᵐ[timeMeasure t] (fun s : ℝ => Ret (A (t-s) (B s (J x)))) := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hsb : s ∈ band := ⟨hs.1, hs.2.le.trans ht.2⟩
    change Ret (A (t-s) (J (restrictAction J Ret B s x))) = _
    rw [hB s hsb x]
  exact ⟨(Ret.integrable_comp hInt).congr hEq.symm,
    (integral_congr_ae hEq).trans (Ret.integral_comp_comm hInt)⟩

private theorem on_positive_interval_eq_open_convolution
    (T R : Action H) (r : ℝ → H) (x : H) (t : ℝ) (ht : t ∈ band)
    (hr : ∀ s ∈ band, r s = R s x) :
    (∫ s in (0 : ℝ)..t, T (t-s) (r s)) =
      ∫ s, T (t-s) (R s x) ∂(timeMeasure t) := by
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  rw [hr s ⟨hs.1, hs.2.le.trans ht.2⟩]

private abbrev Admissible (A : Action H) : Prop :=
  (∀ x : H, ContinuousOn (fun t : ℝ => A t x) band) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ band, ‖A t‖ ≤ B

private theorem admissible_of_norm_bound (A : Action H) (B : ℝ)
    (hA : ContinuousOn A band) (hB : 0 ≤ B) (hBound : ∀ t ∈ band, ‖A t‖ ≤ B) :
    Admissible A :=
  ⟨fun _x => hA.clm_apply continuousOn_const, B, hB, hBound⟩

private theorem admissible_of_rate (A : Action H) (B : ℝ) (m : ℕ)
    (hA : ContinuousOn A band) (hB : 0 ≤ B) (hBound : ∀ t ∈ band, ‖A t‖ ≤ B * t ^ m) :
    Admissible A :=
  admissible_of_norm_bound A B hA hB fun t ht =>
    (hBound t ht).trans <| (mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2) hB).trans_eq
      (mul_one B)

end Transport

run_cmd recordBoundary "ORDERED_RESTRICTION_AND_INTERVAL_CONVERSION"

section CommonReadout

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (μ : Measure X) [IsFiniteMeasure μ]

private theorem common_projected_test_representative
    (P : X → F →L[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 μ)
    (hRange : ∀ v : Lp F 2 μ, v ∈ Set.range J ↔ ((fun p : X => P p (v p)) =ᵐ[μ] v))
    (f : ContinuousMap X F) (hf : ∀ p, P p (f p) = f p) :
    ∃ x : H, (fun p : X => J x p) =ᵐ[μ] f := by
  let v : Lp F 2 μ := ContinuousMap.toLp 2 μ ℂ f
  have hv : (fun p : X => v p) =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
  have hPv : (fun p : X => P p (v p)) =ᵐ[μ] v := by
    filter_upwards [hv] with p hp
    rw [hp, hf p]
  obtain ⟨x, hx⟩ := (hRange v).2 hPv
  exact ⟨x, (show (fun p : X => J x p) =ᵐ[μ] f by rw [hx]; exact hv)⟩

end CommonReadout


local instance : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
local instance : BorelSpace S4 := S4RoundVolume.borelSpace
private abbrev μ := S4RoundVolume.roundVolume
local instance : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1

private abbrev Fiber (n : ℕ) := EuclideanSpace ℂ (Fin (n+n))
private abbrev Ambient (n : ℕ) := Lp (Fiber n) 2 μ
private abbrev Kernel (n : ℕ) := ℝ → S4 × S4 → (Fiber n →L[ℂ] Fiber n)

private abbrev kernelJoin (n : ℕ) (A B : Kernel n) (t : ℝ) (w : S4 × S4) :
    Fiber n →L[ℂ] Fiber n :=
  ∫ s, ∫ z : S4, (A (t-s) (w.1,z)).comp (B s (z,w.2)) ∂μ ∂(timeMeasure t)

private abbrev joint (n : ℕ) (K : Kernel n) : Prop :=
  ContinuousOn (fun q : ℝ × (S4 × S4) => K q.1 q.2) {q | q.1 ∈ band}

private abbrev projected (n : ℕ) (P : S4 → Fiber n →L[ℂ] Fiber n) (K : Kernel n) : Prop :=
  ∀ t ∈ band, ∀ x y : S4, (P x).comp (K t (x,y)) = K t (x,y) ∧
    (K t (x,y)).comp (P y) = K t (x,y)

private theorem continuous_kernel_slice {n : ℕ} {K : Kernel n} (hK : joint n K)
    {t : ℝ} (ht : t ∈ band) : Continuous (K t) :=
  hK.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)

section Readouts

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {n : ℕ}

private abbrev Reads (J : H →ₗᵢ[ℂ] Ambient n) (K : Kernel n) (A : Action H) : Prop :=
  ∀ t ∈ band, ∀ f : H, ∃ g : ContinuousMap S4 (Fiber n),
    (∀ x : S4, Integrable (fun y : S4 => K t (x,y) (J f y)) μ ∧
      g x = (∫ y : S4, K t (x,y) (J f y) ∂μ)) ∧
    ContinuousMap.toLp 2 μ ℂ g = J (A t f)

private theorem restrict_read (K : Kernel n) (A : Action (Ambient n))
    (J : H →ₗᵢ[ℂ] Ambient n) (Ret : Ambient n →L[ℂ] H)
    (hRead : ∀ t ∈ band, ∀ f : Ambient n, ∃ g : ContinuousMap S4 (Fiber n),
      (∀ x : S4, Integrable (fun y : S4 => K t (x,y) (f y)) μ ∧
        g x = (∫ y : S4, K t (x,y) (f y) ∂μ)) ∧
      ContinuousMap.toLp 2 μ ℂ g = A t f)
    (hInter : ∀ t ∈ band, ∀ x : H, J (restrictAction J Ret A t x) = A t (J x)) :
    Reads J K (restrictAction J Ret A) := by
  intro t ht f
  obtain ⟨g, hg, hLg⟩ := hRead t ht (J f)
  exact ⟨g, hg, hLg.trans (hInter t ht f).symm⟩

private theorem pointwise_of_same_native_readouts
    (P : S4 → Fiber n →L[ℂ] Fiber n) (cP : Continuous P)
    (hIdem : ∀ x v, P x (P x v) = P x v) (hAdj : ∀ x, (P x).adjoint = P x)
    (J : H →ₗᵢ[ℂ] Ambient n)
    (hRange : ∀ f : Ambient n, f ∈ Set.range J ↔ ((fun p : S4 => P p (f p)) =ᵐ[μ] f))
    (K L : Kernel n) (hK : joint n K) (hL : joint n L)
    (hPK : projected n P K) (hPL : projected n P L)
    (A B : Action H) (hReadK : Reads J K A) (hReadL : Reads J L B)
    (t : ℝ) (ht : t ∈ band) (hEqual : A t = B t) :
    K t = L t := by
  apply S4SameSpectralDuhamelAndKernelUniqueness.same_projected_continuous_round_kernels_with_equal_l2_actions_are_pointwise_equal
    n P (K t) (L t) cP (continuous_kernel_slice hK ht) (continuous_kernel_slice hL ht)
  · intro x
    refine ⟨hAdj x, ?_⟩
    apply ContinuousLinearMap.ext
    exact hIdem x
  · intro x y
    obtain ⟨hKl, hKr⟩ := hPK t ht x y
    obtain ⟨hLl, hLr⟩ := hPL t ht x y
    exact ⟨(congrArg ((P x).comp) hKr).trans hKl, (congrArg ((P x).comp) hLr).trans hLl⟩
  · intro f hf
    obtain ⟨x, hxRead⟩ := common_projected_test_representative μ P J hRange f hf
    obtain ⟨g, hG, hGJ⟩ := hReadK t ht x
    obtain ⟨h, hH, hHJ⟩ := hReadL t ht x
    refine ⟨g, h, ?_, ?_, hGJ.trans ((congrArg (fun C => J (C x)) hEqual).trans hHJ.symm)⟩
    · intro p
      rw [(hG p).2]
      apply integral_congr_ae
      filter_upwards [hxRead] with y hy
      rw [hy]
    · intro p
      rw [(hH p).2]
      apply integral_congr_ae
      filter_upwards [hxRead] with y hy
      rw [hy]

end Readouts

run_cmd recordBoundary "PROJECTED_POINTWISE_KERNEL_UNIQUENESS"

private def exactNativeHeatClaim : Prop :=
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    ∀ (SP : Type u) (SM : Type v) [NormedAddCommGroup SP] [InnerProductSpace ℂ SP] [CompleteSpace SP]
      [NormedAddCommGroup SM] [InnerProductSpace ℂ SM] [CompleteSpace SM],
    let H := WithLp 2 (SP × SM);
    ∀ n : ℕ,
    let C := EuclideanSpace ℂ (Fin n);
    let F := EuclideanSpace ℂ (Fin (n+n));
    let L := Lp F 2 μ;
    ∀ (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
      (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
      (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
    let QP := S4RoundL2Projection.roundL2FieldOperator n PP cP bP;
    let QM := S4RoundL2Projection.roundL2FieldOperator n PM cM bM;
    ∀ (eP : SP ≃ LinearMap.range QP.toLinearMap) (eM : SM ≃ LinearMap.range QM.toLinearMap)
      (LP : SP →ₗᵢ[ℂ] Lp C 2 μ) (LM : SM →ₗᵢ[ℂ] Lp C 2 μ)
      (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] L)
      (P : S4 → F →L[ℂ] F),
      (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) →
      (∀ p (y : F), P p (P p y) = P p y) →
      (∀ x, LP x = (eP x : Lp C 2 μ)) →
      (∀ x, LM x = (eM x : Lp C 2 μ)) →
      (∀ x : H, (fun p : S4 => J x p) =ᵐ[μ]
        fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p,LM (WithLp.ofLp x).2 p))) →
    let band := Ioc (0 : ℝ) 1;
    let mt := fun t : ℝ => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) t);
    let vol := max 1 (μ.real (Set.univ : Set S4));
    let M := F →L[ℂ] F;
    let Ker := ℝ → S4 × S4 → M;
    let Op := ℝ → H →L[ℂ] H;
    let joint := fun (K : Ker) =>
      ContinuousOn (fun q : ℝ × (S4 × S4) => K q.1 q.2) {q | q.1 ∈ band};
    let projected := fun (K : Ker) =>
      ∀ t ∈ band, ∀ x y : S4, (P x).comp (K t (x,y)) = K t (x,y) ∧
        (K t (x,y)).comp (P y) = K t (x,y);
    let pair := fun (K R : Ker) (t : ℝ) (w : S4 × S4) (p : ℝ × S4) =>
      (K (t-p.1) (w.1,p.2)).comp (R p.1 (p.2,w.2));
    let join := fun (K R : Ker) (t : ℝ) (w : S4 × S4) =>
      ∫ s, ∫ z : S4, pair K R t w (s,z) ∂μ ∂(mt t);
    let conv := fun (A B : Op) (t : ℝ) (x : H) => ∫ s, A (t-s) (B s x) ∂(mt t);
    let read := fun (K : Ker) (A : Op) =>
      ∀ t ∈ band, ∀ f : H,
      ∃ g : ContinuousMap S4 F,
        (∀ x : S4, Integrable (fun y : S4 => K t (x,y) (J f y)) μ ∧
          g x = (∫ y : S4, K t (x,y) (J f y) ∂μ)) ∧
        ContinuousMap.toLp 2 μ ℂ g = J (A t f);
    let gauss := fun (t : ℝ) (w : S4 × S4) =>
      ((4 * Real.pi * t) ^ 2)⁻¹ *
        Real.exp (-(InnerProductGeometry.angle (w.2 : E5) (w.1 : E5) ^ 2) / (4 * t));
    ∀ (ι : Type w) (eig : HilbertBasis ι ℂ H) (ev : ι → ℝ)
      (e : ι → ContinuousMap S4 F) (D₂ : H →ₗ.[ℂ] H) (T : ℝ≥0 → H →L[ℂ] H),
    let Tpos : Op := fun t => T (Real.toNNReal t);
    (∀ i, ContinuousMap.toLp 2 μ ℂ (e i) = J (eig i)) →
    (∀ x y : H, (x,y) ∈ D₂.graph → ∀ i : ι,
      eig.repr y i = (ev i : ℂ) ^ 2 * eig.repr x i) →
    (∀ a : ℝ≥0, ‖T a‖ ≤ 1) →
    (∀ x : H, Continuous (fun a : ℝ≥0 => T a x)) →
    (∀ (a : ℝ≥0) (x : H) (i : ι), eig.repr (T a x) i =
      (Real.exp (-(a : ℝ) * (ev i) ^ 2) : ℂ) * eig.repr x i) →
    (∀ x : S4, (P x).adjoint = P x) →
    ∀ (m : ℕ) (a c r C : ℝ), 0 < m → 0 ≤ a → 0 ≤ c → 0 ≤ r → 0 ≤ C →
    ∀ (Hker Resid Dot Heat : Ker) (U : S4 × S4 → M),
      joint Hker → joint Resid → joint Dot → joint Heat →
      projected Hker → projected Resid → projected Heat →
      (∀ t ∈ band, ∀ x : S4, (∫ y : S4, ‖Hker t (x,y)‖ ∂μ) ≤ a) →
      (∀ t ∈ band, ∀ y : S4, (∫ x : S4, ‖Hker t (x,y)‖ ∂μ) ≤ c) →
      (∀ t ∈ band, ∀ w : S4 × S4, ‖Resid t w‖ ≤ r * t ^ m) →
      (∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) →
      (∀ v : F, Continuous (fun w : S4 × S4 => U w v)) →
      (∀ p : S4, U (p,p) = P p) →
      (∀ t ∈ band, ∀ (w : S4 × S4) (v : F),
        ‖Hker t w v‖ ≤ C * gauss t w * ‖v‖ ∧
        ‖Hker t w v - gauss t w • U w v‖ ≤ C * t * gauss t w * ‖v‖) →
      (∀ (t : ℝ), 0 < t → t < 1 → ∀ (x y : S4) (v : F),
        HasDerivAt (fun s : ℝ => Hker s (x,y) v) (Dot t (x,y) v) t) →
      (∀ (t : ℝ), 0 < t → t < 1 → ∀ (y : S4) (v : F),
        ∃ (x z : H) (k d : ContinuousMap S4 F),
          (x,z) ∈ D₂.graph ∧
          ContinuousMap.toLp 2 μ ℂ k = J x ∧ ContinuousMap.toLp 2 μ ℂ d = J z ∧
          (∀ p : S4, k p = Hker t (p,y) v ∧ d p = Resid t (p,y) v - Dot t (p,y) v)) →
      read Heat Tpos →
    ∃ (cP : Continuous P) (bP : ∀ p y, ‖P p y‖ ≤ ‖y‖),
      let Q := S4RoundL2Projection.roundL2FieldOperator (n+n) P cP bP;
      ∃ Ret : L →L[ℂ] H,
      ‖Ret‖ ≤ 1 ∧ (∀ f : L, J (Ret f) = Q f) ∧ (∀ x : H, Ret (J x) = x) ∧
      ∃ W : ℕ → Ker, W 0 = Resid ∧
      (∀ q : ℕ, joint (W q) ∧ projected (W q)) ∧
      (∀ (q : ℕ) (t : ℝ), t ∈ band → ∀ w : S4 × S4,
        W (q+1) t w = join Resid (W q) t w ∧
        ‖W q t w‖ ≤ (r ^ (q+1) * vol ^ q) * t ^ (m+q) / (q.factorial : ℝ)) ∧
      let sign := fun q : ℕ => (-1 : ℝ) ^ (q+1);
      let Resolvent : Ker := fun t w => ∑' q : ℕ, sign q • W q t w;
      let Corrected : Ker := fun t w => Hker t w + ∑' q : ℕ, sign q • join Hker (W q) t w;
      joint Resolvent ∧ joint Corrected ∧ projected Resolvent ∧ projected Corrected ∧
      ∃ (Aₕ Aᵣ Aₛ Aₖ : Op),
        read Hker Aₕ ∧ read Resid Aᵣ ∧ read Resolvent Aₛ ∧ read Corrected Aₖ ∧
        (∀ t ∈ band, ‖Aₕ t‖ ≤ Real.sqrt (a*c) ∧ ‖Aᵣ t‖ ≤ (r*vol) * t ^ m ∧
          ‖Aₛ t‖ ≤ ((r * Real.exp (r*vol))*vol) * t ^ m) ∧
        (∀ t ∈ band, ∀ x : H,
          Integrable (fun s : ℝ => Aᵣ (t-s) (Aₛ s x)) (mt t) ∧
          Integrable (fun s : ℝ => Aₕ (t-s) (Aₛ s x)) (mt t) ∧
          Aₕ t x = Tpos t x + conv Tpos Aᵣ t x ∧
          Aᵣ t x + Aₛ t x + conv Aᵣ Aₛ t x = 0 ∧
          Aₖ t x = Aₕ t x + conv Aₕ Aₛ t x) ∧
        ∀ t ∈ band, Aₖ t = Tpos t ∧ Corrected t = Heat t ∧
          ∀ w : S4 × S4, ‖Heat t w - Hker t w‖ ≤
            (a * r * Real.exp (r * vol)) * t ^ (m+1)

theorem the_same_round_correction_is_the_actual_native_heat_and_equals_its_projected_kernel_pointwise :
    exactNativeHeatClaim.{u,v,w} := by
  unfold exactNativeHeatClaim
  dsimp only
  intro SP SM _ _ _ _ _ _ n PP PM cPP bPP cPM bPM eP eM LP LM Xi J P hBlock hIdem hLP hLM hJ
    ι eig ev e D₂ T he hDiag hTNorm hTStrong hTMult hAdj
    m a c r C hm ha hc hr hC Hker Resid Dot Heat U hJointH hJointR hJointDot hJointHeat
    hProjectedH hProjectedR hProjectedHeat hHrow hHcol hRrate hExp hU hDiagU hGaussian hDerivative hColumn hReadHeat
  let H := WithLp 2 (SP × SM)
  let Tpos : Action H := fun t => T (Real.toNNReal t)
  let vol := max 1 (μ.real (Set.univ : Set S4))

  obtain ⟨cP, bP, _, hRange, Ret, hRet, hJRet, hRetJ, hLift⟩ :=
    S4SameChiralCoordinateRangeAndNativeReturn.same_chiral_pair_readout_has_the_exact_round_ambient_projection_range_and_left_inverse
      SP SM n PP PM cPP bPP cPM bPM eP eM LP LM Xi J P hBlock hIdem hLP hLM hJ
  let Q := S4RoundL2Projection.roundL2FieldOperator (n+n) P cP bP

  obtain ⟨W, hW0, hW, hWstep, hJointS, hJointK, hProjectedS, hProjectedK, hKernelBound,
      AH, AR, AS, AK, hAmbientReadH, hAmbientReadR, hAmbientReadS, hAmbientReadK,
      hAmbientContH, hAmbientContR, hAmbientContS, _, hAmbientBound, hAmbientEq⟩ :=
    S4SameActualRoundVolterraOperatorActions.the_same_round_volterra_correction_has_exact_schur_actions_and_operator_resolvent
      n m P cP bP Hker Resid a c r ha hc hr hJointH hJointR hProjectedH hProjectedR hHrow hHcol hRrate
  let sign (q : ℕ) := (-1 : ℝ) ^ (q+1)
  let Resolvent : Kernel n := fun t w => ∑' q : ℕ, sign q • W q t w
  let Corrected : Kernel n := fun t w => Hker t w + ∑' q : ℕ, sign q • kernelJoin n Hker (W q) t w
  let Aₕ : Action H := restrictAction J Ret AH
  let Aᵣ : Action H := restrictAction J Ret AR
  let Aₛ : Action H := restrictAction J Ret AS
  let Aₖ : Action H := restrictAction J Ret AK

  have hFixed (t : ℝ) (ht : t ∈ band) :
      Q.comp (AH t) = AH t ∧ Q.comp (AR t) = AR t ∧
        Q.comp (AS t) = AS t ∧ Q.comp (AK t) = AK t := by
    obtain ⟨_, _, _, _, hH, _, hR, _, hS, _, hK⟩ := hAmbientBound t ht
    exact ⟨hH, hR, hS, hK⟩
  have hInterH (t : ℝ) (ht : t ∈ band) := (hLift (AH t) (hFixed t ht).1).1
  have hInterR (t : ℝ) (ht : t ∈ band) := (hLift (AR t) (hFixed t ht).2.1).1
  have hInterS (t : ℝ) (ht : t ∈ band) := (hLift (AS t) (hFixed t ht).2.2.1).1
  have hInterK (t : ℝ) (ht : t ∈ band) := (hLift (AK t) (hFixed t ht).2.2.2).1
  have hReadH : Reads J Hker Aₕ := restrict_read Hker AH J Ret hAmbientReadH hInterH
  have hReadR : Reads J Resid Aᵣ := restrict_read Resid AR J Ret hAmbientReadR hInterR
  have hReadS : Reads J Resolvent Aₛ := restrict_read Resolvent AS J Ret hAmbientReadS hInterS
  have hReadK : Reads J Corrected Aₖ := restrict_read Corrected AK J Ret hAmbientReadK hInterK

  have hContH : ContinuousOn Aₕ band := restrictAction_continuousOn J Ret AH hAmbientContH
  have hContR : ContinuousOn Aᵣ band := restrictAction_continuousOn J Ret AR hAmbientContR
  have hContS : ContinuousOn Aₛ band := restrictAction_continuousOn J Ret AS hAmbientContS
  have hBounds (t : ℝ) (ht : t ∈ band) :
      ‖Aₕ t‖ ≤ Real.sqrt (a*c) ∧ ‖Aᵣ t‖ ≤ (r*vol) * t ^ m ∧
        ‖Aₛ t‖ ≤ ((r * Real.exp (r*vol))*vol) * t ^ m := by
    obtain ⟨hbH, hbR, hbS, _⟩ := hAmbientBound t ht
    obtain ⟨hH, hR, hS, _⟩ := hFixed t ht
    exact ⟨(hLift (AH t) hH).2.trans hbH, (hLift (AR t) hR).2.trans hbR,
      (hLift (AS t) hS).2.trans hbS⟩

  have hNativeEq (t : ℝ) (ht : t ∈ band) (x : H) :
      Integrable (fun s : ℝ => Aᵣ (t-s) (Aₛ s x)) (timeMeasure t) ∧
      Integrable (fun s : ℝ => Aₕ (t-s) (Aₛ s x)) (timeMeasure t) ∧
      Aᵣ t x + Aₛ t x + (∫ s, Aᵣ (t-s) (Aₛ s x) ∂(timeMeasure t)) = 0 ∧
      Aₖ t x = Aₕ t x + (∫ s, Aₕ (t-s) (Aₛ s x) ∂(timeMeasure t)) := by
    obtain ⟨hIAR, hIAH, hZero, hEq⟩ := hAmbientEq t ht (J x)
    obtain ⟨hIR, hConvR⟩ := restrict_ordered_convolution J Ret AR AS hInterS t ht x hIAR
    obtain ⟨hIH, hConvH⟩ := restrict_ordered_convolution J Ret AH AS hInterS t ht x hIAH
    refine ⟨hIR, hIH, ?_, ?_⟩
    · rw [hConvR]
      change Ret (AR t (J x)) + Ret (AS t (J x)) +
        Ret (∫ s, AR (t-s) (AS s (J x)) ∂(timeMeasure t)) = 0
      have hZero' : AR t (J x) + AS t (J x) +
          (∫ s, AR (t-s) (AS s (J x)) ∂(timeMeasure t)) = 0 := hZero
      rw [← map_add, ← map_add, hZero', map_zero]
    · rw [hConvH]
      change Ret (AK t (J x)) = Ret (AH t (J x)) +
        Ret (∫ s, AH (t-s) (AS s (J x)) ∂(timeMeasure t))
      have hEq' : AK t (J x) = AH t (J x) +
          (∫ s, AH (t-s) (AS s (J x)) ∂(timeMeasure t)) := hEq
      rw [← map_add, hEq']

  have hVol : 0 ≤ vol := le_trans zero_le_one (le_max_left _ _)
  have hRbound : 0 ≤ r * vol := mul_nonneg hr hVol
  obtain ⟨_, hUZero, _, _, _, hUCont, hRCont⟩ :=
    S4NativeParametrixStrongZeroAndResidualExtension.original_parametrix_and_residual_have_the_same_native_strong_values_at_zero
      n P Hker U hExp hU hDiagU
      (fun t ht ht₁ v => (continuous_kernel_slice hJointH ⟨ht,ht₁⟩).clm_apply continuous_const)
      C hC (fun t ht ht₁ => hGaussian t ⟨ht,ht₁⟩) cP bP hIdem
      H J Ret hJRet hRetJ Aₕ Aᵣ hContH hContR hReadH
      (Real.sqrt (a*c)) (r*vol) m (Real.sqrt_nonneg _) hRbound hm
      (fun t ht => ⟨(hBounds t ht).1, (hBounds t ht).2.1⟩)

  let U₀ (t : ℝ) := if 0 < t then Aₕ t else ContinuousLinearMap.id ℂ H
  let R₀ (t : ℝ) := if 0 < t then Aᵣ t else (0 : H →L[ℂ] H)
  have hDuhamel (t : ℝ) (ht : t ∈ band) (x : H) :
      Aₕ t x = Tpos t x + (∫ s, Tpos (t-s) (Aᵣ s x) ∂(timeMeasure t)) := by
    have hU0 : U₀ 0 x = x := congrArg (fun F : H →L[ℂ] H => F x) hUZero
    have hReadU (s : ℝ) (hs : s ∈ band) :
        ∃ g : ContinuousMap S4 (Fiber n),
          (∀ p : S4, Integrable (fun y : S4 => Hker s (p,y) (J x y)) μ ∧
            g p = (∫ y : S4, Hker s (p,y) (J x y) ∂μ)) ∧
          ContinuousMap.toLp 2 μ ℂ g = J (U₀ s x) := by
      simpa only [U₀, ite_eq_left hs.1] using hReadH s hs x
    have hReadErr (s : ℝ) (hs : s ∈ band) :
        ∃ g : ContinuousMap S4 (Fiber n),
          (∀ p : S4, Integrable (fun y : S4 => Resid s (p,y) (J x y)) μ ∧
            g p = (∫ y : S4, Resid s (p,y) (J x y) ∂μ)) ∧
          ContinuousMap.toLp 2 μ ℂ g = J (R₀ s x) := by
      simpa only [R₀, ite_eq_left hs.1] using hReadR s hs x
    have hSpectral :=
      S4ActualProjectedColumnSpectralDuhamel.same_original_projected_column_equation_gives_actual_native_spectral_duhamel
        (n+n) H ι eig ev J e D₂ T he hDiag hTNorm hTStrong hTMult Hker Dot Resid
        (hJointH.mono (fun _ h => h.1)) (hJointDot.mono (fun _ h => h.1)) (hJointR.mono (fun _ h => h.1))
        hDerivative hColumn x (fun s => U₀ s x) (fun s => R₀ s x)
        (hUCont x) (hRCont.clm_apply continuousOn_const) hU0 hReadU hReadErr
    have hEq := (hSpectral.2 t ht.1.le ht.2).2
    have hIntegral := on_positive_interval_eq_open_convolution Tpos Aᵣ (fun s => R₀ s x)
      x t ht (fun s hs => by simp only [R₀, ite_eq_left hs.1])
    change U₀ t x = Tpos t x + (∫ s in (0 : ℝ)..t, Tpos (t-s) (R₀ s x)) at hEq
    rw [hIntegral] at hEq
    simpa only [U₀, ite_eq_left ht.1] using hEq

  have hAdH : Admissible Aₕ :=
    admissible_of_norm_bound Aₕ _ hContH (Real.sqrt_nonneg _) fun t ht => (hBounds t ht).1
  have hAdT : Admissible Tpos :=
    ⟨fun x => ((hTStrong x).comp continuous_real_toNNReal).continuousOn, 1, zero_le_one,
      fun t _ => hTNorm (Real.toNNReal t)⟩
  have hAdR : Admissible Aᵣ :=
    admissible_of_rate Aᵣ (r*vol) m hContR hRbound fun t ht => (hBounds t ht).2.1
  have hAdS : Admissible Aₛ :=
    admissible_of_rate Aₛ ((r * Real.exp (r*vol))*vol) m hContS
      (mul_nonneg (mul_nonneg hr (Real.exp_pos _).le) hVol) fun t ht => (hBounds t ht).2.2
  have hOperator (t : ℝ) (ht : t ∈ band) : Aₖ t = Tpos t := by
    apply ContinuousLinearMap.ext
    intro x
    have hCanc :=
      (S4StrongActionVolterraCancellation.right_volterra_correction_cancels_the_same_spectral_duhamel_residual
        H Aₕ Tpos Aᵣ Aₛ hAdH hAdT hAdR hAdS hDuhamel
        (fun s hs y => (hNativeEq s hs y).2.2.1) t ht x).2
    exact (hNativeEq t ht x).2.2.2.trans hCanc
  have hPointwise (t : ℝ) (ht : t ∈ band) : Corrected t = Heat t :=
    pointwise_of_same_native_readouts P cP hIdem hAdj J hRange Corrected Heat hJointK hJointHeat
      hProjectedK hProjectedHeat Aₖ Tpos hReadK hReadHeat t ht (hOperator t ht)

  refine ⟨cP, bP, Ret, hRet, hJRet, hRetJ, W, hW0, hW, hWstep,
    hJointS, hJointK, hProjectedS, hProjectedK, Aₕ, Aᵣ, Aₛ, Aₖ,
    hReadH, hReadR, hReadS, hReadK, hBounds, ?_, ?_⟩
  · intro t ht x
    obtain ⟨hIR, hIH, hZero, hCorrected⟩ := hNativeEq t ht x
    exact ⟨hIR, hIH, hDuhamel t ht x, hZero, hCorrected⟩
  · intro t ht
    refine ⟨hOperator t ht, hPointwise t ht, ?_⟩
    intro w
    obtain ⟨_, _, _, _, _, hEstimate⟩ := hKernelBound t ht w
    have hEstimate' : ‖Corrected t w - Hker t w‖ ≤
        (a * r * Real.exp (r * vol)) * t ^ (m+1) := hEstimate
    rw [hPointwise t ht] at hEstimate'
    exact hEstimate'

run_cmd recordBoundary "ACTUAL_NATIVE_HEAT_EQUALS_CORRECTED_POINTWISE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualPointwiseSpectralVolterraHeatIdentification
