import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Hilbert
import KnotHolonomy.ProofExecution20261113.S4RoundMeasuredJetEvaluation
import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume

noncomputable section

open Manifold Module MeasureTheory Set Filter Function
open KnotHolonomy.ProofExecution20261113
open S4NativeMeasuredJetQuotient S4NativeRoundL2Hilbert
open scoped Manifold InnerProductSpace BigOperators ENNReal Topology Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetHilbert

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B245:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4cfb33faeb63_B245_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B245" then
    IO.FS.withFile "B245_RESIDENT_BOUNDARIES.log" .append fun out => do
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
private abbrev X (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev μ := S4RoundVolume.roundVolume
private abbrev C (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev B (n : ℕ) := PiLp 2 (fun _ : Fin 5 => C n)
private abbrev W (n : ℕ) := EuclideanSpace ℂ (Fin (5 * n))
private abbrev JetL2 (n : ℕ) := Lp (W n) 2 μ
private abbrev SectionL2 (n : ℕ) := Lp (C n) 2 μ

section JetAlgebra

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]

private abbrev encode {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] C n)
    (e : B n ≃ₗᵢ[ℂ] W n) (p : S4) (L : Jet V p) : W n :=
  e (WithLp.toLp 2 (fun i : Fin 5 => I p (L (X p i))))

private theorem encode_block {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] C n)
    (e : B n ≃ₗᵢ[ℂ] W n) (p : S4) (L : Jet V p) (i : Fin 5) :
    e.symm (encode I e p L) i = I p (L (X p i)) := by
  simp only [encode, e.symm_apply_apply]

private theorem jet_evaluation_sum (p : S4) (L : Jet V p) (z : T p) :
    L z = ∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) z • L (X p i) := by
  have h := (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 z
  calc
    L z = L (∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) z • X p i) :=
      congrArg L h.symm
    _ = _ := by simp only [map_sum, map_smul]

private theorem pointwise_zero_of_blocks {n : ℕ}
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n)
    (p : S4) (L : Jet V p) (h : encode I e p L = 0) :
    ∀ z : T p, L z = 0 := by
  have hz (i : Fin 5) : L (X p i) = 0 := by
    apply (I p).injective
    have hi := congrArg (fun y : W n => e.symm y i) h
    simpa only [encode_block, map_zero, PiLp.zero_apply] using! hi
  intro z
  rw [jet_evaluation_sum p L z]
  simp only [hz, smul_zero, Finset.sum_const_zero]

private theorem pointwise_add_of_blocks {n : ℕ}
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n)
    (p : S4) (L L₁ L₂ : Jet V p) (h : encode I e p L = encode I e p L₁ + encode I e p L₂) :
    ∀ z : T p, L z = L₁ z + L₂ z := by
  have hz (i : Fin 5) : L (X p i) = L₁ (X p i) + L₂ (X p i) := by
    apply (I p).injective
    have hi := congrArg (fun y : W n => e.symm y i) h
    simpa only [encode_block, map_add, PiLp.add_apply] using! hi
  intro z
  rw [jet_evaluation_sum p L z, jet_evaluation_sum p L₁ z, jet_evaluation_sum p L₂ z]
  simp only [hz, smul_add, Finset.sum_add_distrib]

private theorem pointwise_smul_of_blocks {n : ℕ}
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n)
    (p : S4) (L L₁ : Jet V p) (a : ℂ) (h : encode I e p L = a • encode I e p L₁) :
    ∀ z : T p, L z = a • L₁ z := by
  have hz (i : Fin 5) : L (X p i) = a • L₁ (X p i) := by
    apply (I p).injective
    have hi := congrArg (fun y : W n => e.symm y i) h
    simpa only [encode_block, map_smul, PiLp.smul_apply] using! hi
  intro z
  rw [jet_evaluation_sum p L z, jet_evaluation_sum p L₁ z]
  simp only [hz, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]

run_cmd recordBoundary "NATIVE_ALL_TANGENT_VECTOR_OPERATIONS_END"

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

private theorem transport_jet_hilbert (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] C n) (e : B n ≃ₗᵢ[ℂ] W n)
    (R : Submodule ℂ (JetL2 n)) (Rsection : Submodule ℂ (SectionL2 n))
    (E : Quotient (roundJetSetoid V F) ≃ R)
    (hClosed : IsClosed (R : Set (JetL2 n)))
    (hForward : ∀ s : RoundJetRaw V F,
      (fun p : S4 => (E (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[μ]
        (fun p : S4 => encode I e p (s.1 p)))
    (hRepresent : ∀ f : R, ∃ s : RoundJetRaw V F,
      E.symm f = Quotient.mk (roundJetSetoid V F) s)
    (hInner : ∀ s t : RoundJetRaw V F,
      inner ℂ (E (Quotient.mk (roundJetSetoid V F) s)).1
          (E (Quotient.mk (roundJetSetoid V F) t)).1 =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ)
    (hNorm : ∀ s : RoundJetRaw V F,
      ‖(E (Quotient.mk (roundJetSetoid V F) s)).1‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ)
    (evalRange : Fin 5 → R →L[ℂ] Rsection)
    (hEval : ∀ (i : Fin 5) (f : R),
      (fun p : S4 => (evalRange i f).1 p) =ᵐ[μ] fun p : S4 => e.symm (f.1 p) i)
    (hEvalNorm : ∀ i (f : R), ‖evalRange i f‖ ≤ ‖f‖)
    (hEvalInner : ∀ f g : R,
      inner ℂ f.1 g.1 = ∑ i : Fin 5, inner ℂ (evalRange i f).1 (evalRange i g).1)
    (hEvalEnergy : ∀ f : R, ‖f‖ ^ 2 = ∑ i : Fin 5, ‖evalRange i f‖ ^ 2) :
    let QJet := Quotient (roundJetSetoid V F)
    letI := E.normedAddCommGroup
    letI : TopologicalSpace QJet := E.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI := quotientInnerProductSpace E
    CompleteSpace QJet ∧
    (∃ r : RoundJetRaw V F, Quotient.mk (roundJetSetoid V F) r = (0 : QJet) ∧
      ∀ᵐ p ∂μ, ∀ z : T p, r.1 p z = 0) ∧
    (∀ s t : RoundJetRaw V F, ∃ r : RoundJetRaw V F,
      Quotient.mk (roundJetSetoid V F) r = Quotient.mk (roundJetSetoid V F) s + Quotient.mk (roundJetSetoid V F) t ∧
      ∀ᵐ p ∂μ, ∀ z : T p, r.1 p z = s.1 p z + t.1 p z) ∧
    (∀ (a : ℂ) (s : RoundJetRaw V F), ∃ r : RoundJetRaw V F,
      Quotient.mk (roundJetSetoid V F) r = a • Quotient.mk (roundJetSetoid V F) s ∧
      ∀ᵐ p ∂μ, ∀ z : T p, r.1 p z = a • s.1 p z) ∧
    (∀ s t : RoundJetRaw V F,
      inner ℂ (Quotient.mk (roundJetSetoid V F) s) (Quotient.mk (roundJetSetoid V F) t) =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ) ∧
    (∀ s : RoundJetRaw V F,
      ‖(Quotient.mk (roundJetSetoid V F) s)‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ) ∧
    ∃ eval : Fin 5 → QJet →L[ℂ] Rsection,
      (∀ (i : Fin 5) (s : RoundJetRaw V F),
        (fun p : S4 => (eval i (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[μ]
          (fun p : S4 => I p (s.1 p (X p i)))) ∧
      (∀ (i : Fin 5) (f : QJet), ‖eval i f‖ ≤ ‖f‖) ∧
      (∀ f g : QJet, inner ℂ f g = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
      (∀ f : QJet, ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2) := by
  let QJet := Quotient (roundJetSetoid V F)
  letI := E.normedAddCommGroup
  letI : TopologicalSpace QJet := E.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace E
  letI : CompleteSpace R := hClosed.isComplete.completeSpace_coe
  let cls : RoundJetRaw V F → QJet := Quotient.mk (roundJetSetoid V F)
  let EAdd : QJet ≃+ R := E.addEquiv
  let ELin : QJet ≃ₗ[ℂ] R := EAdd.linearEquiv ℂ
  let EIso : QJet ≃ᵢ R := ⟨E, isometry_iff_dist_eq.mpr (fun _ _ => rfl)⟩
  let ELinIso : QJet ≃ₗᵢ[ℂ] R :=
    { toLinearEquiv := ELin
      norm_map' := fun _ => rfl }
  have hZero : E (0 : QJet) = (0 : R) := EAdd.map_zero
  have hAdd (q r : QJet) : E (q + r) = E q + E r := EAdd.map_add q r
  have hSmul (a : ℂ) (q : QJet) : E (a • q) = a • E q := ELin.map_smul a q
  have hRep (q : QJet) : ∃ r : RoundJetRaw V F, cls r = q := by
    obtain ⟨r, hr⟩ := hRepresent (E q)
    exact ⟨r, hr.symm.trans (E.symm_apply_apply q)⟩
  have hRepEval (r : RoundJetRaw V F) (q : QJet) (hr : cls r = q) :
      (fun p : S4 => (E q).1 p) =ᵐ[μ] (fun p : S4 => encode I e p (r.1 p)) := by
    rw [← hr]
    exact hForward r
  refine ⟨EIso.completeSpace, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hRep (0 : QJet)
    refine ⟨r, hr, ?_⟩
    have hp : (fun p : S4 => (E (0 : QJet)).1 p) =ᵐ[μ] (fun _ : S4 => (0 : W n)) := by
      rw [hZero]
      exact Lp.coeFn_zero (W n) 2 μ
    filter_upwards [hp, hRepEval r 0 hr] with p h0 hr'
    exact pointwise_zero_of_blocks I e p (r.1 p) (hr'.symm.trans h0)
  · intro s t
    obtain ⟨r, hr⟩ := hRep (cls s + cls t)
    refine ⟨r, hr, ?_⟩
    have hp : (fun p : S4 => (E (cls s + cls t)).1 p) =ᵐ[μ]
        (fun p : S4 => (E (cls s)).1 p + (E (cls t)).1 p) := by
      rw [hAdd]
      exact Lp.coeFn_add (E (cls s)).1 (E (cls t)).1
    filter_upwards [hp, hRepEval r (cls s + cls t) hr, hForward s, hForward t] with p hps hr' hs ht
    exact pointwise_add_of_blocks I e p (r.1 p) (s.1 p) (t.1 p)
      (hr'.symm.trans (hps.trans (congrArg₂ (· + ·) hs ht)))
  · intro a s
    obtain ⟨r, hr⟩ := hRep (a • cls s)
    refine ⟨r, hr, ?_⟩
    have hp : (fun p : S4 => (E (a • cls s)).1 p) =ᵐ[μ]
        (fun p : S4 => a • (E (cls s)).1 p) := by
      rw [hSmul]
      exact Lp.coeFn_smul a (E (cls s)).1
    filter_upwards [hp, hRepEval r (a • cls s) hr, hForward s] with p hps hr' hs
    exact pointwise_smul_of_blocks I e p (r.1 p) (s.1 p) a
      (hr'.symm.trans (hps.trans (congrArg (fun y : W n => a • y) hs)))
  · intro s t
    calc
      inner ℂ (cls s) (cls t) = inner ℂ (E (cls s)) (E (cls t)) :=
        quotientInnerProductSpace_value E (cls s) (cls t)
      _ = ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ := hInner s t
  · intro s
    change ‖(E (cls s)).1‖ ^ 2 = ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ
    exact hNorm s
  · let eval (i : Fin 5) : QJet →L[ℂ] Rsection :=
      (evalRange i).comp ELinIso.toLinearIsometry.toContinuousLinearMap
    refine ⟨eval, ?_, ?_, ?_, ?_⟩
    · intro i s
      have hBlock : (fun p : S4 => (eval i (cls s)).1 p) =ᵐ[μ]
          (fun p : S4 => e.symm ((E (cls s)).1 p) i) :=
        hEval i (E (cls s))
      apply hBlock.trans
      filter_upwards [hForward s] with p hp
      exact (congrArg (fun y : W n => e.symm y i) hp).trans (encode_block I e p (s.1 p) i)
    · intro i f
      exact hEvalNorm i (E f)
    · intro f g
      calc
        inner ℂ f g = inner ℂ (E f) (E g) := quotientInnerProductSpace_value E f g
        _ = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1 := hEvalInner (E f) (E g)
    · intro f
      exact hEvalEnergy (E f)

end JetAlgebra

run_cmd recordBoundary "HILBERT_AND_SECTION_RANGE_EVALUATIONS_END"

theorem exists_native_measured_jet_hilbert :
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
    ∀ (hP : Continuous P)
      (hPn : ∀ p (v : EuclideanSpace ℂ (Fin n)), ‖P p v‖ ≤ ‖v‖),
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
    let μ := S4RoundVolume.roundVolume;
    let Qsection := S4RoundL2Projection.roundL2FieldOperator n P hP hPn;
    let Rsection := LinearMap.range Qsection.toLinearMap;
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
            ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
          (let QJet := Quotient (roundJetSetoid V F);
           letI := E.normedAddCommGroup;
           letI : TopologicalSpace QJet :=
             (E.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
           letI := S4NativeRoundL2Hilbert.quotientInnerProductSpace E;
           CompleteSpace QJet ∧
           (∃ r : RoundJetRaw V F,
             Quotient.mk (roundJetSetoid V F) r = (0 : QJet) ∧
             ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = 0) ∧
           (∀ s t : RoundJetRaw V F,
             ∃ r : RoundJetRaw V F,
               Quotient.mk (roundJetSetoid V F) r =
                 Quotient.mk (roundJetSetoid V F) s + Quotient.mk (roundJetSetoid V F) t ∧
               ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = s.1 p v + t.1 p v) ∧
           (∀ (a : ℂ) (s : RoundJetRaw V F),
             ∃ r : RoundJetRaw V F,
               Quotient.mk (roundJetSetoid V F) r = a • Quotient.mk (roundJetSetoid V F) s ∧
               ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = a • s.1 p v) ∧
           (∀ s t : RoundJetRaw V F,
             inner ℂ (Quotient.mk (roundJetSetoid V F) s) (Quotient.mk (roundJetSetoid V F) t) =
               ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ) ∧
           (∀ s : RoundJetRaw V F,
             ‖(Quotient.mk (roundJetSetoid V F) s)‖ ^ 2 =
               ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ) ∧
           ∃ eval : Fin 5 → QJet →L[ℂ] Rsection,
             (∀ (i : Fin 5) (s : RoundJetRaw V F),
               (fun p : S4 => (eval i (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[μ]
                 (fun p : S4 => I p (s.1 p (X p i)))) ∧
             (∀ (i : Fin 5) (f : QJet), ‖eval i f‖ ≤ ‖f‖) ∧
             (∀ f g : QJet, inner ℂ f g = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
             (∀ f : QJet, ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2)) := by
  intro V F _ _ _ _ _ _ _ _ _ n I J P hI hJ hJI hPV hPc hPn hPi
  obtain ⟨e, D, K, he, hD, hKc, hKn, hKVal, hClosed, hRange,
    E, hForward, hInverse, hInner, hNorm⟩ :=
    S4NativeMeasuredJetQuotient.exists_native_measured_jet_quotient V F n I J P
      hI hJ hJI hPV hPc hPn hPi
  obtain ⟨evalRange, hEval, hEvalNorm, hEvalInner, hEvalEnergy⟩ :=
    S4RoundMeasuredJetEvaluation.round_measured_jet_evaluations n P hPc hPn hPi e K hKc hKn hRange
  let Q := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hKc hKn
  let R := LinearMap.range Q.toLinearMap
  let Qsection := S4RoundL2Projection.roundL2FieldOperator n P hPc hPn
  let Rsection := LinearMap.range Qsection.toLinearMap
  have hRepresent (f : R) : ∃ s : RoundJetRaw V F, E.symm f = Quotient.mk (roundJetSetoid V F) s := by
    obtain ⟨s, hs, _⟩ := hInverse f
    exact ⟨s, hs⟩
  refine ⟨e, D, K, he, hD, hKc, hKn, hKVal, hClosed, hRange, E,
    hForward, hInverse, hInner, hNorm, ?_⟩
  exact transport_jet_hilbert (V := V) (F := F) n I e R Rsection E hClosed
    hForward hRepresent hInner hNorm evalRange hEval hEvalNorm hEvalInner hEvalEnergy

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetHilbert
