import KnotHolonomy.ProofExecution20261113.S4NativeJetContinuousCoordinates
import KnotHolonomy.ProofExecution20261113.S4RoundMeasuredJetProjector
import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Manifold Module MeasureTheory Set Filter Function
open KnotHolonomy.ProofExecution20261113
open scoped Manifold InnerProductSpace BigOperators ENNReal Topology Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B241:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eb27f63aef46_B241_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B241" then
    IO.FS.withFile "B241_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev S4 := S4StereographicMetric.S4
private abbrev T (p : S4) := TangentSpace (𝓡 4) p
private abbrev Jet (V : S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)] (p : S4) :=
  T p →L[ℝ] V p
private abbrev JetModel (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  S4StereographicMetric.E4 →L[ℝ] F
private abbrev X (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev c (p : S4) (i : Fin 5) :=
  inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ))
private abbrev μ := S4RoundVolume.roundVolume
private abbrev C (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev B (n : ℕ) := PiLp 2 (fun _ : Fin 5 => C n)
private abbrev W (n : ℕ) := EuclideanSpace ℂ (Fin (5 * n))
private abbrev JetL2 (n : ℕ) := Lp (W n) 2 μ

abbrev RoundJetRaw :
  ∀ (V : S4StereographicMetric.S4 → Type u) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V], Type u := by
  intro V F _ _ _ _ _ _ _
  letI : MeasurableSpace (Bundle.TotalSpace (JetModel F) (Jet V)) := borel _
  exact {s : (p : S4) → Jet V p //
    AEMeasurable (fun p : S4 => Bundle.TotalSpace.mk' (JetModel F) (E := Jet V) p (s p)) μ ∧
    Integrable (fun p : S4 => ∑ i : Fin 5, ‖s p (X p i)‖ ^ 2) μ}

theorem roundJetRaw_value :
  ∀ (V : S4StereographicMetric.S4 → Type u) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V],
    let S4 := S4StereographicMetric.S4;
    let H := fun p : S4 => TangentSpace (𝓡 4) p →L[ℝ] V p;
    let M := S4StereographicMetric.E4 →L[ℝ] F;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    letI : MeasurableSpace (Bundle.TotalSpace M H) := borel _;
    RoundJetRaw V F =
      {s : (p : S4) → H p //
        AEMeasurable (fun p : S4 => Bundle.TotalSpace.mk' M (E := H) p (s p))
          S4RoundVolume.roundVolume ∧
        Integrable (fun p : S4 => ∑ i : Fin 5, ‖s p (X p i)‖ ^ 2) S4RoundVolume.roundVolume} := by
  intro V F _ _ _ _ _ _ _
  rfl

def roundJetSetoid :
  ∀ (V : S4StereographicMetric.S4 → Type u) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V], Setoid (RoundJetRaw V F) := by
  intro V F _ _ _ _ _ _ _
  refine ⟨fun s t => ∀ᵐ p ∂μ, s.1 p = t.1 p, ⟨?_, ?_, ?_⟩⟩
  · intro s
    exact Filter.Eventually.of_forall (fun _ => rfl)
  · intro s t h
    filter_upwards [h] with p hp using hp.symm
  · intro s t r hst htr
    filter_upwards [hst, htr] with p hp hq using hp.trans hq

theorem roundJetSetoid_value :
  ∀ (V : S4StereographicMetric.S4 → Type u) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V],
    ∀ s t : RoundJetRaw V F,
      (roundJetSetoid V F).r s t ↔ ∀ᵐ p ∂S4RoundVolume.roundVolume, s.1 p = t.1 p := by
  intro V F _ _ _ _ _ _ _ s t
  rfl

run_cmd recordBoundary "LITERAL_NATIVE_RAW_AND_AE_SETOID_END"

section NativeJet

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]

private abbrev encode {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] C n)
    (e : B n ≃ₗᵢ[ℂ] W n) (p : S4) (L : Jet V p) : W n :=
  e (WithLp.toLp 2 (fun i : Fin 5 => I p (L (X p i))))

private abbrev decode {n : ℕ} (J : (p : S4) → C n →ₗ[ℂ] V p)
    (e : B n ≃ₗᵢ[ℂ] W n) (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] Jet V p)
    (p : S4) (x : W n) : Jet V p :=
  D p (fun i : Fin 5 => J p (e.symm x i))

private abbrev energy (p : S4) (L : Jet V p) : ℝ :=
  ∑ i : Fin 5, ‖L (X p i)‖ ^ 2

private abbrev admissibleCoordinates {n : ℕ}
    (P : S4 → C n →L[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n) (p : S4) (x : W n) : Prop :=
  (∀ i : Fin 5, P p (e.symm x i) = e.symm x i) ∧
    (∑ i : Fin 5, (c p i : ℂ) • e.symm x i) = 0

private theorem encode_block {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] C n)
    (e : B n ≃ₗᵢ[ℂ] W n) (p : S4) (L : Jet V p) (i : Fin 5) :
    e.symm (encode I e p L) i = I p (L (X p i)) := by
  simp only [encode, e.symm_apply_apply] <;> rfl

private theorem native_jet_coordinate_spec (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (J : (p : S4) → C n →ₗ[ℂ] V p)
    (P : S4 → C n →L[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n)
    (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] Jet V p)
    (hJI : ∀ p (z : V p), J p (I p z) = z)
    (hP : ∀ p (z : C n), P p z = I p (J p z))
    (hRadial : ∀ (p : S4) (L : Jet V p),
      (∑ i : Fin 5, c p i • L (X p i)) = 0 ∧ D p (fun i => L (X p i)) = L)
    (hEval : ∀ (p : S4) (y : Fin 5 → V p) (j : Fin 5),
      D p y (X p j) = y j - c p j • (∑ i : Fin 5, c p i • y i)) :
    (∀ p (L : Jet V p), decode J e D p (encode I e p L) = L) ∧
    (∀ p (L : Jet V p), admissibleCoordinates P e p (encode I e p L)) ∧
    (∀ p (x : W n), admissibleCoordinates P e p x → encode I e p (decode J e D p x) = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p L
    have hy : (fun i : Fin 5 => J p (e.symm (encode I e p L) i)) =
        fun i => L (X p i) := by
      funext i
      rw [encode_block, hJI]
    change D p (fun i => J p (e.symm (encode I e p L) i)) = L
    rw [hy]
    exact (hRadial p L).2
  · intro p L
    constructor
    · intro i
      rw [encode_block, hP, hJI]
    · have hSum : (∑ i : Fin 5, (c p i : ℂ) • e.symm (encode I e p L) i) =
          ∑ i : Fin 5, (I p).toLinearMap (c p i • L (X p i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [encode_block, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul] <;> rfl
      rw [hSum, ← map_sum, (hRadial p L).1, map_zero]
  · intro p x hx
    have hJRad : (∑ i : Fin 5, c p i • J p (e.symm x i)) = 0 := by
      calc
        (∑ i : Fin 5, c p i • J p (e.symm x i)) =
            ∑ i : Fin 5, J p ((c p i : ℂ) • e.symm x i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> rfl
        _ = J p (∑ i : Fin 5, (c p i : ℂ) • e.symm x i) := (map_sum _ _ _).symm
        _ = 0 := by rw [hx.2, map_zero]
    apply e.symm.injective
    apply WithLp.ofLp_injective 2
    funext j
    change e.symm (encode I e p (decode J e D p x)) j = e.symm x j
    rw [encode_block]
    change I p (D p (fun i : Fin 5 => J p (e.symm x i)) (X p j)) = e.symm x j
    rw [hEval, hJRad, smul_zero, sub_zero, ← hP p, hx.1 j]

private theorem encode_norm_square {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] C n)
    (e : B n ≃ₗᵢ[ℂ] W n) (p : S4) (L : Jet V p) :
    ‖encode I e p L‖ ^ 2 = energy p L := by
  rw [encode, e.norm_map, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖I p (L (X p i))‖ ^ 2 = ‖L (X p i)‖ ^ 2
  rw [(I p).norm_map]

private theorem encode_inner {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] C n)
    (e : B n ≃ₗᵢ[ℂ] W n) (p : S4) (L L' : Jet V p) :
    inner ℂ (encode I e p L) (encode I e p L') =
      ∑ i : Fin 5, inner ℂ (L (X p i)) (L' (X p i)) := by
  simp only [encode, e.inner_map_map, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (I p).inner_map_map _ _

run_cmd recordBoundary "NATIVE_JET_POINTWISE_COORDINATES_END"

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

private theorem encoded_memLp (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n)
    (hEnc : Continuous (fun q : Bundle.TotalSpace (JetModel F) (Jet V) =>
      encode I e q.proj q.snd))
    (s : RoundJetRaw V F) : MemLp (fun p : S4 => encode I e p (s.1 p)) 2 μ := by
  letI : MeasurableSpace (Bundle.TotalSpace (JetModel F) (Jet V)) := borel _
  letI : BorelSpace (Bundle.TotalSpace (JetModel F) (Jet V)) := ⟨rfl⟩
  have hBundle : AEMeasurable
      (fun p : S4 => Bundle.TotalSpace.mk' (JetModel F) (E := Jet V) p (s.1 p)) μ := s.2.1
  have hMeas : AEMeasurable (fun p : S4 => encode I e p (s.1 p)) μ :=
    hEnc.measurable.comp_aemeasurable' hBundle
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
  simpa only [encode_norm_square, energy] using s.2.2

private def decoded_raw (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (J : (p : S4) → C n →ₗ[ℂ] V p)
    (e : B n ≃ₗᵢ[ℂ] W n) (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] Jet V p)
    (hDec : Continuous (fun y : S4 × W n => Bundle.TotalSpace.mk' (JetModel F) (E := Jet V)
      y.1 (decode J e D y.1 y.2)))
    (f : JetL2 n) (hFixed : ∀ᵐ p ∂μ, encode I e p (decode J e D p (f p)) = f p) :
    RoundJetRaw V F := by
  let s (p : S4) : Jet V p := decode J e D p (f p)
  refine ⟨s, ?_, ?_⟩
  · letI : MeasurableSpace (Bundle.TotalSpace (JetModel F) (Jet V)) := borel _
    letI : BorelSpace (Bundle.TotalSpace (JetModel F) (Jet V)) := ⟨rfl⟩
    have hf : Measurable (fun p : S4 => f p) := (Lp.stronglyMeasurable f).measurable
    have hp : Measurable (fun p : S4 => (p, f p)) := measurable_id.prodMk hf
    exact hDec.measurable.comp_aemeasurable' hp.aemeasurable
  · have hSq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    apply (integrable_congr ?_).mp hSq
    filter_upwards [hFixed] with p hp
    change ‖f p‖ ^ 2 = energy p (decode J e D p (f p))
    calc
      ‖f p‖ ^ 2 = ‖encode I e p (decode J e D p (f p))‖ ^ 2 :=
        congrArg (fun z : W n => ‖z‖ ^ 2) hp.symm
      _ = _ := encode_norm_square I e p (decode J e D p (f p))

run_cmd recordBoundary "JET_L2_MEASURABLE_FORWARD_AND_RAW_REP_END"

private theorem identify_jet_quotient (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (J : (p : S4) → C n →ₗ[ℂ] V p)
    (P : S4 → C n →L[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n)
    (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] Jet V p)
    (R : Submodule ℂ (JetL2 n))
    (hRange : ∀ f : JetL2 n, f ∈ R ↔ ∀ᵐ p ∂μ, admissibleCoordinates P e p (f p))
    (hEnc : Continuous (fun q : Bundle.TotalSpace (JetModel F) (Jet V) =>
      encode I e q.proj q.snd))
    (hDec : Continuous (fun y : S4 × W n => Bundle.TotalSpace.mk' (JetModel F) (E := Jet V)
      y.1 (decode J e D y.1 y.2)))
    (hLeft : ∀ p (L : Jet V p), decode J e D p (encode I e p L) = L)
    (hImage : ∀ p (L : Jet V p), admissibleCoordinates P e p (encode I e p L))
    (hRight : ∀ p (x : W n), admissibleCoordinates P e p x →
      encode I e p (decode J e D p x) = x) :
    ∃ E : Quotient (roundJetSetoid V F) ≃ R,
      (∀ s : RoundJetRaw V F,
        (fun p : S4 => (E (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[μ]
          (fun p : S4 => encode I e p (s.1 p))) ∧
      (∀ f : R, ∃ s : RoundJetRaw V F,
        E.symm f = Quotient.mk (roundJetSetoid V F) s ∧
        ∀ p : S4, s.1 p = decode J e D p (f.1 p)) ∧
      (∀ s t : RoundJetRaw V F,
        inner ℂ (E (Quotient.mk (roundJetSetoid V F) s)).1
          (E (Quotient.mk (roundJetSetoid V F) t)).1 =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ) ∧
      (∀ s : RoundJetRaw V F,
        ‖(E (Quotient.mk (roundJetSetoid V F) s)).1‖ ^ 2 = ∫ p : S4, energy p (s.1 p) ∂μ) := by
  let asLp (s : RoundJetRaw V F) : JetL2 n :=
    (encoded_memLp n I e hEnc s).toLp (fun p : S4 => encode I e p (s.1 p))
  have hAsLp (s : RoundJetRaw V F) : (fun p : S4 => asLp s p) =ᵐ[μ]
      (fun p : S4 => encode I e p (s.1 p)) :=
    (encoded_memLp n I e hEnc s).coeFn_toLp
  have hInRange (s : RoundJetRaw V F) : asLp s ∈ R := by
    apply (hRange (asLp s)).2
    filter_upwards [hAsLp s] with p hp
    change asLp s p = encode I e p (s.1 p) at hp
    rw [hp]
    exact hImage p (s.1 p)
  let pack (s : RoundJetRaw V F) : R := ⟨asLp s, hInRange s⟩
  have hPack (s t : RoundJetRaw V F) (h : (roundJetSetoid V F).r s t) : pack s = pack t := by
    apply Subtype.ext
    apply Lp.ext
    have hst : ∀ᵐ p ∂μ, s.1 p = t.1 p := h
    filter_upwards [hAsLp s, hAsLp t, hst] with p hs ht hp
    change asLp s p = asLp t p
    exact hs.trans ((congrArg (encode I e p) hp).trans ht.symm)
  have hFixed (f : R) : ∀ᵐ p ∂μ, encode I e p (decode J e D p (f.1 p)) = f.1 p := by
    filter_upwards [(hRange f.1).1 f.2] with p hp
    exact hRight p (f.1 p) hp
  let chosen (f : R) : RoundJetRaw V F := decoded_raw n I J e D hDec f.1 (hFixed f)
  let E : Quotient (roundJetSetoid V F) ≃ R :=
    { toFun := Quotient.lift pack hPack
      invFun := fun f => Quotient.mk (roundJetSetoid V F) (chosen f)
      left_inv := by
        intro q
        refine Quotient.inductionOn q ?_
        intro s
        apply Quotient.sound
        change ∀ᵐ p ∂μ, (chosen (pack s)).1 p = s.1 p
        filter_upwards [hAsLp s] with p hp
        change decode J e D p (asLp s p) = s.1 p
        change asLp s p = encode I e p (s.1 p) at hp
        rw [hp, hLeft]
      right_inv := by
        intro f
        apply Subtype.ext
        apply Lp.ext
        change (fun p : S4 => asLp (chosen f) p) =ᵐ[μ] (fun p : S4 => f.1 p)
        filter_upwards [hAsLp (chosen f), hFixed f] with p hs hp
        exact hs.trans hp }
  have hForward (s : RoundJetRaw V F) :
      (fun p : S4 => (E (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[μ]
        (fun p : S4 => encode I e p (s.1 p)) := hAsLp s
  have hInner (s t : RoundJetRaw V F) :
      inner ℂ (E (Quotient.mk (roundJetSetoid V F) s)).1
        (E (Quotient.mk (roundJetSetoid V F) t)).1 =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hForward s, hForward t] with p hs ht
    rw [hs, ht]
    exact encode_inner I e p (s.1 p) (t.1 p)
  refine ⟨E, hForward, ?_, hInner, ?_⟩
  · intro f
    exact ⟨chosen f, rfl, fun _ => rfl⟩
  · intro s
    let f := (E (Quotient.mk (roundJetSetoid V F) s)).1
    have hpoint (p : S4) :
        (∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (s.1 p (X p i))) = (energy p (s.1 p) : ℂ) := by
      change (∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (s.1 p (X p i))) =
        Complex.ofRealCLM (∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using!
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (s.1 p (X p i)))
    calc
      ‖f‖ ^ 2 = Complex.re (inner ℂ f f) := norm_sq_eq_re_inner (𝕜 := ℂ) f
      _ = Complex.re (∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (s.1 p (X p i)) ∂μ) :=
        congrArg Complex.re (hInner s s)
      _ = ∫ p : S4, energy p (s.1 p) ∂μ := by
        simp_rw [hpoint]
        rw [integral_complex_ofReal, Complex.ofReal_re]

end NativeJet

run_cmd recordBoundary "ORIGINAL_JET_QUOTIENT_INNER_NORM_END"

theorem exists_native_measured_jet_quotient :
  ∀ (V : S4StereographicMetric.S4 → Type u) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
    (n : ℕ)
    (I : (p : S4StereographicMetric.S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (J : (p : S4StereographicMetric.S4) → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] V p)
    (P : S4StereographicMetric.S4 → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
    Continuous (fun q : Bundle.TotalSpace F V => I q.proj q.snd) →
    Continuous (fun y : S4StereographicMetric.S4 × EuclideanSpace ℂ (Fin n) =>
      Bundle.TotalSpace.mk' F y.1 (J y.1 y.2)) →
    (∀ p (v : V p), J p (I p v) = v) →
    (∀ p (v : EuclideanSpace ℂ (Fin n)), P p v = I p (J p v)) →
    Continuous P →
    (∀ p (v : EuclideanSpace ℂ (Fin n)), ‖P p v‖ ≤ ‖v‖) →
    (∀ p (v : EuclideanSpace ℂ (Fin n)), P p (P p v) = P p v) →
    let S4 := S4StereographicMetric.S4;
    let H := fun p : S4 => TangentSpace (𝓡 4) p →L[ℝ] V p;
    let M := S4StereographicMetric.E4 →L[ℝ] F;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    let C := EuclideanSpace ℂ (Fin n);
    let B := PiLp 2 (fun _ : Fin 5 => C);
    let W := EuclideanSpace ℂ (Fin (5 * n));
    let c := fun (p : S4) (i : Fin 5) =>
      inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
    ∃ (e : B ≃ₗᵢ[ℂ] W)
      (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] H p)
      (K : S4 → W →L[ℂ] W),
      (∀ (y : B) (i : Fin 5) (j : Fin n), e y (finProdFinEquiv (i, j)) = y i j) ∧
      (∀ (p : S4) (y : Fin 5 → V p) (v : TangentSpace (𝓡 4) p),
        D p y v = ∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) v • y i) ∧
      ∃ (hK : Continuous K) (hKn : ∀ p (y : W), ‖K p y‖ ≤ ‖y‖),
        (∀ p (y : B) (i : Fin 5), e.symm (K p (e y)) i =
          P p (y i - (c p i : ℂ) • (∑ j : Fin 5, (c p j : ℂ) • y j))) ∧
        let Q := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hK hKn;
        let R := LinearMap.range Q.toLinearMap;
        IsClosed (R : Set (Lp W 2 S4RoundVolume.roundVolume)) ∧
        (∀ f : Lp W 2 S4RoundVolume.roundVolume, f ∈ R ↔
          ∀ᵐ p ∂S4RoundVolume.roundVolume,
            (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
              (∑ i : Fin 5, (c p i : ℂ) • e.symm (f p) i) = 0) ∧
        ∃ E : Quotient (roundJetSetoid V F) ≃ R,
          (∀ s : RoundJetRaw V F,
            (fun p : S4 => (E (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
              (fun p : S4 => e ((WithLp.toLp 2 (fun i : Fin 5 => I p (s.1 p (X p i)))) : B))) ∧
          (∀ f : R, ∃ s : RoundJetRaw V F,
            E.symm f = Quotient.mk (roundJetSetoid V F) s ∧
              ∀ p : S4, s.1 p = D p (fun i : Fin 5 => J p (e.symm (f.1 p) i))) ∧
          (∀ s t : RoundJetRaw V F,
            inner ℂ (E (Quotient.mk (roundJetSetoid V F) s)).1
              (E (Quotient.mk (roundJetSetoid V F) t)).1 =
            ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i))
              ∂S4RoundVolume.roundVolume) ∧
          (∀ s : RoundJetRaw V F,
            ‖(E (Quotient.mk (roundJetSetoid V F) s)).1‖ ^ 2 =
            ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂S4RoundVolume.roundVolume) := by
  intro V F _ _ _ _ _ _ _ _ _ n I J P hI hJ hJI hP hPc hPn hPi
  obtain ⟨e, K, hE, hKc, hKn, hK, _hKi, _hKFixed, _hQn, _hQi, hClosed, _hQ, hRange⟩ :=
    S4RoundMeasuredJetProjector.exists_round_measured_jet_projector n P hPc hPn hPi
  obtain ⟨D, hEncBlocks, hDecBlocks, hD, hRadial, hEval, _hNorm⟩ :=
    S4NativeJetContinuousCoordinates.exists_native_jet_continuous_coordinates V F n I J hI hJ
  have hEnc : Continuous (fun q : Bundle.TotalSpace (JetModel F) (Jet V) =>
      encode I e q.proj q.snd) := e.continuous.comp hEncBlocks
  have hLift : Continuous (fun y : S4 × W n => (y.1, e.symm y.2)) :=
    continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  have hDec : Continuous (fun y : S4 × W n => Bundle.TotalSpace.mk' (JetModel F) (E := Jet V)
      y.1 (decode J e D y.1 y.2)) :=
    hDecBlocks.comp hLift
  obtain ⟨hLeft, hImage, hRight⟩ :=
    native_jet_coordinate_spec (V := V) n I J P e D hJI hP hRadial hEval
  let Q := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hKc hKn
  let R := LinearMap.range Q.toLinearMap
  have hRange' (f : JetL2 n) : f ∈ R ↔ ∀ᵐ p ∂μ, admissibleCoordinates P e p (f p) :=
    hRange f
  refine ⟨e, D, K, hE, hD, hKc, hKn, hK, hClosed, hRange', ?_⟩
  exact identify_jet_quotient (V := V) (F := F) n I J P e D R
    hRange' hEnc (by exact hDec) hLeft hImage hRight

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
