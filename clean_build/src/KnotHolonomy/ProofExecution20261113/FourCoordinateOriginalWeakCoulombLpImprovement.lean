import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombPerturbationNamespaced
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombIntoWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevCoulombInjectivity
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombTwoExponentFixedPoint

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalWeakCoulombLpImprovement.b382FactOneLeTop : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalWeakCoulombLpImprovement

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B382:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7adeadb676a4_B382_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B382" then
    IO.FS.withFile "B382_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev EVolume : Measure E4 := volume
private abbrev ScalarLp (p : ENNReal) := Lp ℝ p EVolume
private abbrev VectorLp (p : ENNReal) := Fin 4 → ScalarLp p
private abbrev JetLp (p : ENNReal) := Fin 4 → Fin 4 → ScalarLp p
private abbrev Coefficients := Fin 4 → Matrix (Fin 4) (Fin 4) ℝ

private def colorLift {m : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (Fin m → E) →L[ℝ] (Fin m → F) :=
  ContinuousLinearMap.pi fun c : Fin m => T.comp (ContinuousLinearMap.proj (R := ℝ) c)

private abbrev Graph (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] :=
  FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r'

private abbrev FlatInjective (A : Coefficients) (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] : Prop :=
  ∀ u v : Graph p p' r r',
    (∀ a : Fin 4,
      (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp u.val).2 j i x)
        =ᵐ[EVolume] fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp v.val).2 j i x) →
    u = v

private theorem flat_injective_of_real (A : Coefficients) (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
    (s : ℝ) (he : ENNReal.ofReal s = r)
    (h : letI : Fact (1 ≤ ENNReal.ofReal s) := ⟨he.symm ▸ (Fact.out : 1 ≤ r)⟩
         letI : ENNReal.HolderConjugate (ENNReal.ofReal s) r' :=
           he.symm ▸ inferInstanceAs (ENNReal.HolderConjugate r r')
         FlatInjective A p p' (ENNReal.ofReal s) r') :
    FlatInjective A p p' r r' := by
  subst r
  exact h

private theorem representation_transport {p : ENNReal} (u : ScalarLp p) (f : E4 → ℝ)
    (h : (fun x : E4 => u x) =ᵐ[EVolume] f) :
    ∃ hf : MemLp f p EVolume, hf.toLp f = u := by
  let hf := (Lp.memLp u).ae_eq h
  exact ⟨hf, Lp.ext (hf.coeFn_toLp.trans h.symm)⟩

private theorem contraction_nnnorm (t p : ℝ≥0) (B : ℝ)
    (hP : (p : ℝ) ≤ B) (h : ((t : ℝ) + 1) * B < 1) : t * p < 1 := by
  have ht : (t : ℝ) ≤ (t : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  have hReal : (t : ℝ) * (p : ℝ) < 1 :=
    (mul_le_mul ht hP p.2 (t.2.trans ht)).trans_lt h
  exact_mod_cast hReal

run_cmd recordBoundary "ACTUAL_COLORWISE_OPERATOR_AND_FLAT_INJECTIVITY_LINK_END"

private abbrev RawVector := Fin 4 → E4 → ℝ
private abbrev RawJet := Fin 4 → Fin 4 → E4 → ℝ

private abbrev SourceAgreement {m : ℕ} (f : Fin m → VectorLp 2) (g : Fin m → VectorLp 3) :=
  ∀ c a, (fun x : E4 => f c a x) =ᵐ[EVolume] (fun x : E4 => g c a x)

private abbrev SourceSupport {m : ℕ} (K : Set E4) (g : Fin m → VectorLp 3) :=
  ∀ c a, (fun x : E4 => g c a x) =ᵐ[EVolume.restrict Kᶜ] (0 : E4 → ℝ)

private abbrev ScalarLift (p : ENNReal) (g : RawVector) (h : ∀ a, MemLp (g a) p EVolume) : VectorLp p :=
  fun a => (h a).toLp (g a)

private theorem common_coulomb_readouts {m : ℕ}
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
    (Q₂ : VectorLp 2 →L[ℝ] VectorLp 4) (Q₃ : VectorLp 3 →L[ℝ] VectorLp 12)
    (G₂ : VectorLp 2 →L[ℝ] JetLp 2) (G₃ : VectorLp 3 →L[ℝ] JetLp 3)
    (hQ : ∀ (K : Set E4), IsCompact K → ∀ g : RawVector,
      (∀ a : Fin 4, g a =ᵐ[EVolume.restrict Kᶜ] (0 : E4 → ℝ)) →
      ∀ (h₂ : ∀ a, MemLp (g a) 2 EVolume) (h₃ : ∀ a, MemLp (g a) 3 EVolume) (i : Fin 4),
        (fun x : E4 => Q₂ (ScalarLift 2 g h₂) i x) =ᵐ[EVolume]
          fun x : E4 => Q₃ (ScalarLift 3 g h₃) i x)
    (hG : ∀ g : RawVector,
      ∀ (h₂ : ∀ a, MemLp (g a) 2 EVolume) (h₃ : ∀ a, MemLp (g a) 3 EVolume) (j i : Fin 4),
        (fun x : E4 => G₂ (ScalarLift 2 g h₂) j i x) =ᵐ[EVolume]
          fun x : E4 => G₃ (ScalarLift 3 g h₃) j i x)
    (K : Set E4) (hK : IsCompact K) (f : Fin m → VectorLp 2) (g : Fin m → VectorLp 3)
    (hAgree : SourceAgreement f g) (hSupport : SourceSupport K g) :
    (∀ (c : Fin m) (i : Fin 4), (fun x : E4 => Q₂ (f c) i x) =ᵐ[EVolume]
      fun x : E4 => Q₃ (g c) i x) ∧
    (∀ (c : Fin m) (j i : Fin 4), (fun x : E4 => G₂ (f c) j i x) =ᵐ[EVolume]
      fun x : E4 => G₃ (g c) j i x) := by
  have hRepresent₂ (c : Fin m) (a : Fin 4) :=
    representation_transport (f c a) (fun x : E4 => g c a x) (hAgree c a)
  have hRepresent₃ (c : Fin m) (a : Fin 4) :=
    representation_transport (g c a) (fun x : E4 => g c a x) Filter.EventuallyEq.rfl
  choose hMem₂ hRecover₂ using hRepresent₂
  choose hMem₃ hRecover₃ using hRepresent₃
  have hSource₂ (c : Fin m) : ScalarLift 2 (fun a x => g c a x) (hMem₂ c) = f c :=
    funext (hRecover₂ c)
  have hSource₃ (c : Fin m) : ScalarLift 3 (fun a x => g c a x) (hMem₃ c) = g c :=
    funext (hRecover₃ c)
  constructor
  · intro c i
    have h := hQ K hK (fun a x => g c a x) (hSupport c) (hMem₂ c) (hMem₃ c) i
    rw [hSource₂ c, hSource₃ c] at h
    exact h
  · intro c j i
    have h := hG (fun a x => g c a x) (hMem₂ c) (hMem₃ c) j i
    rw [hSource₂ c, hSource₃ c] at h
    exact h

private abbrev literalPerturbation {m : ℕ}
    (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → ScalarLp ⊤)
    (B : Fin m → Fin 4 → Fin m → Fin 4 → ScalarLp 4)
    (s : Fin m → RawVector) (J : Fin m → RawJet) (c : Fin m) (a : Fin 4) (x : E4) :=
  (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * J d j i x) -
    (∑ d : Fin m, ∑ i : Fin 4, B c a d i x * s d i x)

private theorem literal_perturbation_congr {m : ℕ}
    (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → ScalarLp ⊤)
    (B : Fin m → Fin 4 → Fin m → Fin 4 → ScalarLp 4)
    (s t : Fin m → RawVector) (J H : Fin m → RawJet)
    (hs : ∀ d i, s d i =ᵐ[EVolume] t d i)
    (hJ : ∀ d j i, J d j i =ᵐ[EVolume] H d j i)
    (c : Fin m) (a : Fin 4) :
    literalPerturbation E B s J c a =ᵐ[EVolume] literalPerturbation E B t H c a := by
  have hAllSection := ae_all_iff.2 fun d : Fin m => ae_all_iff.2 fun i : Fin 4 => hs d i
  have hAllJet := ae_all_iff.2 fun d : Fin m => ae_all_iff.2 fun j : Fin 4 =>
    ae_all_iff.2 fun i : Fin 4 => hJ d j i
  filter_upwards [hAllSection, hAllJet] with x hxSection hxJet
  simp only [literalPerturbation, hxSection, hxJet]

run_cmd recordBoundary "COMPACT_SOURCE_AND_LITERAL_PERTURBATION_COMPATIBILITY_HELPERS_END"

theorem original_weak_coulomb_improves_from_two_to_three :
  let μ : Measure E4 := volume;
    let S := fun (ξ : Fin 4 → ℝ) =>
      (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
         -ξ 1,  ξ 0, -ξ 3,  ξ 2;
         -ξ 2,  ξ 3,  ξ 0, -ξ 1;
         -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
    let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
    let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
    ∀ (p₂' p₃' r₄' r₁₂' : ENNReal)
      [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
      [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')] [Fact (1 ≤ r₁₂')]
      [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
      [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂']
      [ENNReal.HolderTriple ⊤ 2 2] [ENNReal.HolderTriple ⊤ 3 3]
      [ENNReal.HolderTriple 4 4 2] [ENNReal.HolderTriple 4 12 3],
      let X₂ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 2 p₂' 4 r₄';
      let X₃ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
      ∀ (m : ℕ),
        let U₂ := Fin m → X₂;
        let U₃ := Fin m → X₃;
        let V₂ := Fin m → Fin 4 → Lp ℝ 2 μ;
        let V₃ := Fin m → Fin 4 → Lp ℝ 3 μ;
        let L₂ := fun (u : U₂) (c : Fin m) (a : Fin 4) (x : E4) =>
          ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp (u c).1).2 j i x;
        let L₃ := fun (u : U₃) (c : Fin m) (a : Fin 4) (x : E4) =>
          ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp (u c).1).2 j i x;
        ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧
        ∀ (K : Set E4), IsCompact K →
        ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
          (B : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ 4 μ)
          (M_E M_B : ℝ), 0 ≤ M_E → 0 ≤ M_B →
          (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) → (∀ c a d i, ‖B c a d i‖ ≤ M_B) →
          (∀ c a d j i, (fun x : E4 => E c a d j i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
          (∀ c a d i, (fun x : E4 => B c a d i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
          C₂ * ((m : ℝ) * (16 * M_E + 4 * M_B)) < 1 →
          C₃ * ((m : ℝ) * (16 * M_E + 4 * M_B)) < 1 →
          let P₂ := fun (u : U₂) (c : Fin m) (a : Fin 4) (x : E4) =>
            (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
              E c a d j i x * (WithLp.ofLp (u d).1).2 j i x) -
            (∑ d : Fin m, ∑ i : Fin 4, B c a d i x * (WithLp.ofLp (u d).1).1 i x);
          let P₃ := fun (u : U₃) (c : Fin m) (a : Fin 4) (x : E4) =>
            (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
              E c a d j i x * (WithLp.ofLp (u d).1).2 j i x) -
            (∑ d : Fin m, ∑ i : Fin 4, B c a d i x * (WithLp.ofLp (u d).1).1 i x);
          ∀ (f₂ : V₂) (f₃ : V₃),
            (∀ c a, (fun x : E4 => f₂ c a x) =ᵐ[μ] (fun x : E4 => f₃ c a x)) →
            (∀ c a, (fun x : E4 => f₃ c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            ∀ (v₂ : U₂),
              (∀ c a, L₂ v₂ c a =ᵐ[μ] (fun x : E4 => f₂ c a x + P₂ v₂ c a x)) →
              ∃ (v₃ : U₃),
                (∀ c i, (fun x : E4 => (WithLp.ofLp (v₂ c).1).1 i x) =ᵐ[μ]
                  (fun x : E4 => (WithLp.ofLp (v₃ c).1).1 i x)) ∧
                (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₂ c).1).2 j i x) =ᵐ[μ]
                  (fun x : E4 => (WithLp.ofLp (v₃ c).1).2 j i x)) ∧
                (∀ c a, L₃ v₃ c a =ᵐ[μ] (fun x : E4 => f₃ c a x + P₃ v₃ c a x)) ∧
                (∀ w₃ : U₃, (∀ c a, L₃ w₃ c a =ᵐ[μ] (fun x : E4 => f₃ c a x + P₃ w₃ c a x)) →
                  w₃ = v₃) := by
  intro μ S A _D p₂' p₃' r₄' r₁₂' hp₃ hr₄ hr₁₂ hp₂' hp₃' hr₄' hr₁₂'
    hpp₂ hpp₃ hrr₄ hrr₁₂ htTop₂ htTop₃ htProd₂ htProd₃ X₂ X₃ m U₂ U₃ V₂ V₃ L₂ L₃
  obtain ⟨_, _, q₂, q₃, g₂, g₃, _, _, _, _, _, _, _, _,
    _, _, _, _, hWeak₂, hWeak₃, hGradCommon, _, hSectionCommon, t₂, t₃,
    ht₂, ht₃, _, _⟩ :=
    FourCoordinateCoulombIntoWeakSobolevGraph.original_common_coulomb_into_weak_sobolev_graph
      p₂' p₃' r₄' r₁₂'
  let T₂ : V₂ →L[ℝ] U₂ := colorLift t₂
  let T₃ : V₃ →L[ℝ] U₃ := colorLift t₃
  have hT₂Val (f : V₂) (c : Fin m) :
      (T₂ f c).val = WithLp.toLp 1 (q₂ (f c), g₂ (f c)) := ht₂ (f c)
  have hT₃Val (f : V₃) (c : Fin m) :
      (T₃ f c).val = WithLp.toLp 1 (q₃ (f c), g₃ (f c)) := ht₃ (f c)
  have hFlat₂ (f : V₂) (c : Fin m) (a : Fin 4) :
      L₂ (T₂ f) c a =ᵐ[μ] fun x : E4 => f c a x := by
    change (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4,
      A j a i * (WithLp.ofLp (T₂ f c).val).2 j i x) =ᵐ[μ] _
    rw [hT₂Val f c]
    exact (hWeak₂ (f c)).2 a
  have hFlat₃ (f : V₃) (c : Fin m) (a : Fin 4) :
      L₃ (T₃ f) c a =ᵐ[μ] fun x : E4 => f c a x := by
    change (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4,
      A j a i * (WithLp.ofLp (T₃ f c).val).2 j i x) =ᵐ[μ] _
    rw [hT₃Val f c]
    exact (hWeak₃ (f c)).2 a
  have hInject₂ : FlatInjective A 2 p₂' 4 r₄' := by
    have e : ENNReal.ofReal (4 : ℝ) = (4 : ENNReal) := ENNReal.ofReal_ofNat 4
    letI : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := ⟨e.symm ▸ (Fact.out : 1 ≤ (4 : ENNReal))⟩
    letI : ENNReal.HolderConjugate (ENNReal.ofReal (4 : ℝ)) r₄' :=
      e.symm ▸ inferInstanceAs (ENNReal.HolderConjugate 4 r₄')
    exact flat_injective_of_real A 2 p₂' 4 r₄' 4 e
      (FourCoordinateWeakSobolevCoulombInjectivity.original_weak_sobolev_coulomb_green_and_injective
        2 p₂' 4 r₄' (by norm_num)).2
  have hInject₃ : FlatInjective A 3 p₃' 12 r₁₂' := by
    have e : ENNReal.ofReal (12 : ℝ) = (12 : ENNReal) := ENNReal.ofReal_ofNat 12
    letI : Fact (1 ≤ ENNReal.ofReal (12 : ℝ)) :=
      ⟨e.symm ▸ (Fact.out : 1 ≤ (12 : ENNReal))⟩
    letI : ENNReal.HolderConjugate (ENNReal.ofReal (12 : ℝ)) r₁₂' :=
      e.symm ▸ inferInstanceAs (ENNReal.HolderConjugate 12 r₁₂')
    exact flat_injective_of_real A 3 p₃' 12 r₁₂' 12 e
      (FourCoordinateWeakSobolevCoulombInjectivity.original_weak_sobolev_coulomb_green_and_injective
        3 p₃' 12 r₁₂' (by norm_num)).2
  run_tac do
    let _ ← recordBoundary "R1_V4_FLAT_LINKS_READY"
    pure ()
  let C₂ := ‖T₂‖ + 1
  let C₃ := ‖T₃‖ + 1
  refine ⟨C₂, C₃, add_pos_of_nonneg_of_pos (norm_nonneg T₂) zero_lt_one,
    add_pos_of_nonneg_of_pos (norm_nonneg T₃) zero_lt_one, ?_⟩
  intro K hK E B M_E M_B hME hMB hNormE hNormB hSuppE hSuppB hSmall₂ hSmall₃
    P₂ P₃ f₂ f₃ hForcing hSupported v₂ hEquation
  run_tac do
    let _ ← recordBoundary "R1_V4_POSITIVE_CONSTANTS_READY"
    pure ()
  obtain ⟨p₂, hPNorm₂, hP₂⟩ :=
    FourCoordinateWeakCoulombPerturbationNamespaced.original_finite_color_weak_coulomb_perturbation
      2 p₂' 4 r₄' m K hK E B M_E M_B hME hMB hNormE hNormB hSuppE hSuppB
  obtain ⟨p₃, hPNorm₃, hP₃⟩ :=
    FourCoordinateWeakCoulombPerturbationNamespaced.original_finite_color_weak_coulomb_perturbation
      3 p₃' 12 r₁₂' m K hK E B M_E M_B hME hMB hNormE hNormB hSuppE hSuppB
  run_tac do
    let _ ← recordBoundary "R1_V4_ACTUAL_PERTURBATIONS_READY"
    pure ()
  let agrees (f : V₂) (g : V₃) :=
    ∀ c a, (fun x : E4 => f c a x) =ᵐ[μ] (fun x : E4 => g c a x)
  let supported (f : V₃) :=
    ∀ c a, (fun x : E4 => f c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)
  let same (u : U₂) (v : U₃) :=
    (∀ c i, (fun x : E4 => (WithLp.ofLp (u c).val).1 i x) =ᵐ[μ]
      (fun x : E4 => (WithLp.ofLp (v c).val).1 i x)) ∧
    (∀ c j i, (fun x : E4 => (WithLp.ofLp (u c).val).2 j i x) =ᵐ[μ]
      (fun x : E4 => (WithLp.ofLp (v c).val).2 j i x))
  have hCompatibleT (f : V₂) (g : V₃) (h : agrees f g) (hSupp : supported g) :
      same (T₂ f) (T₃ g) := by
    obtain ⟨hSection, hJet⟩ := common_coulomb_readouts q₂ q₃ g₂ g₃ hSectionCommon hGradCommon
      K hK f g h hSupp
    constructor
    · intro c i
      change (fun x : E4 => (WithLp.ofLp (T₂ f c).val).1 i x) =ᵐ[μ]
        (fun x : E4 => (WithLp.ofLp (T₃ g c).val).1 i x)
      rw [hT₂Val f c, hT₃Val g c]
      exact hSection c i
    · intro c j i
      change (fun x : E4 => (WithLp.ofLp (T₂ f c).val).2 j i x) =ᵐ[μ]
        (fun x : E4 => (WithLp.ofLp (T₃ g c).val).2 j i x)
      rw [hT₂Val f c, hT₃Val g c]
      exact hJet c j i
  run_tac do
    let _ ← recordBoundary "R1_V4_ACTUAL_T_COMPATIBILITY_READY"
    pure ()
  have hCompatibleP (u : U₂) (v : U₃) (h : same u v) : agrees (p₂ u) (p₃ v) := by
    intro c a
    run_tac do
      let _ ← recordBoundary "R1_V5_P_TEST_INPUTS_READY"
      pure ()
    let s₂ : Fin m → RawVector := fun d i x => (WithLp.ofLp (u d).val).1 i x
    let s₃ : Fin m → RawVector := fun d i x => (WithLp.ofLp (v d).val).1 i x
    let J₂ : Fin m → RawJet := fun d j i x => (WithLp.ofLp (u d).val).2 j i x
    let J₃ : Fin m → RawJet := fun d j i x => (WithLp.ofLp (v d).val).2 j i x
    have hSec : ∀ d i, s₂ d i =ᵐ[EVolume] s₃ d i := h.1
    have hJet : ∀ d j i, J₂ d j i =ᵐ[EVolume] J₃ d j i := h.2
    run_tac do
      let _ ← recordBoundary "R1_V5_P_RAW_VALUES_READY"
      pure ()
    have hLiteral := literal_perturbation_congr E B s₂ s₃ J₂ J₃ hSec hJet c a
    run_tac do
      let _ ← recordBoundary "R1_V5_P_LITERAL_AE_READY"
      pure ()
    have hRead₂ : (fun x : E4 => p₂ u c a x) =ᵐ[EVolume] literalPerturbation E B s₂ J₂ c a :=
      (hP₂ u c a).1
    have hRead₃ : (fun x : E4 => p₃ v c a x) =ᵐ[EVolume] literalPerturbation E B s₃ J₃ c a :=
      (hP₃ v c a).1
    run_tac do
      let _ ← recordBoundary "R1_V5_P_PARENT_READOUTS_READY"
      pure ()
    exact hRead₂.trans (hLiteral.trans hRead₃.symm)
  have hp₃Supported (u : U₃) : supported (p₃ u) := fun c a => (hP₃ u c a).2
  run_tac do
    let _ ← recordBoundary "R1_V5_P_SUPPORT_READY"
    pure ()
  let bound : ℝ := (m : ℝ) * (16 * M_E + 4 * M_B)
  have hNo₂ : (↑‖p₂‖₊ : ℝ) ≤ bound := hPNorm₂
  have hNo₃ : (↑‖p₃‖₊ : ℝ) ≤ bound := hPNorm₃
  run_tac do
    let _ ← recordBoundary "R1_V6_P_NNNORM_BOUNDS_READY"
    pure ()
  have hBound₂ : ((↑‖T₂‖₊ : ℝ) + 1) * bound < 1 := hSmall₂
  have hBound₃ : ((↑‖T₃‖₊ : ℝ) + 1) * bound < 1 := hSmall₃
  run_tac do
    let _ ← recordBoundary "R1_V6_USER_SMALLNESS_READY"
    pure ()
  have hContract₂ : ‖T₂‖₊ * ‖p₂‖₊ < 1 :=
    contraction_nnnorm ‖T₂‖₊ ‖p₂‖₊ bound hNo₂ hBound₂
  have hContract₃ : ‖T₃‖₊ * ‖p₃‖₊ < 1 :=
    contraction_nnnorm ‖T₃‖₊ ‖p₃‖₊ bound hNo₃ hBound₃
  run_tac do
    let _ ← recordBoundary "R1_V6_ACTUAL_CONTRACTIONS_READY"
    pure ()
  obtain ⟨w₂, w₃, hw₂, hw₃, hSame, hUnique₂, hUnique₃⟩ :=
    FourCoordinateCoulombTwoExponentFixedPoint.original_two_exponent_weak_coulomb_fixed_points
      p₂' p₃' r₄' r₁₂' m K hK T₂ T₃ p₂ p₃ hContract₂ hContract₃
      hCompatibleT hCompatibleP hp₃Supported f₂ f₃ hForcing hSupported
  run_tac do
    let _ ← recordBoundary "R1_V4_ACTUAL_FIXED_POINTS_READY"
    pure ()
  have hSum₂ (v : U₂) (c : Fin m) (a : Fin 4) :
      (fun x : E4 => (f₂ + p₂ v) c a x) =ᵐ[μ] fun x : E4 => f₂ c a x + P₂ v c a x :=
    (Lp.coeFn_add (f₂ c a) (p₂ v c a)).trans (Filter.EventuallyEq.rfl.add (hP₂ v c a).1)
  have hSum₃ (v : U₃) (c : Fin m) (a : Fin 4) :
      (fun x : E4 => (f₃ + p₃ v) c a x) =ᵐ[μ] fun x : E4 => f₃ c a x + P₃ v c a x :=
    (Lp.coeFn_add (f₃ c a) (p₃ v c a)).trans (Filter.EventuallyEq.rfl.add (hP₃ v c a).1)
  run_tac do
    let _ ← recordBoundary "R1_V4_ACTUAL_SUM_READOUTS_READY"
    pure ()
  have hv₂Fixed : v₂ = T₂ (f₂ + p₂ v₂) := by
    funext c
    exact hInject₂ (v₂ c) (T₂ (f₂ + p₂ v₂) c) fun a =>
      (hEquation c a).trans ((hSum₂ v₂ c a).symm.trans (hFlat₂ (f₂ + p₂ v₂) c a).symm)
  have hv₂Eq : v₂ = w₂ := hUnique₂ v₂ hv₂Fixed
  have hAgreement : same v₂ w₃ := by
    rw [hv₂Eq]
    exact hSame
  refine ⟨w₃, hAgreement.1, hAgreement.2, ?_, ?_⟩
  · intro c a
    exact (Filter.EventuallyEq.of_eq (congrArg (fun v : U₃ => L₃ v c a) hw₃)).trans
      ((hFlat₃ (f₃ + p₃ w₃) c a).trans (hSum₃ w₃ c a))
  · intro v hEq
    apply hUnique₃ v
    funext c
    exact hInject₃ (v c) (T₃ (f₃ + p₃ v) c) fun a =>
      (hEq c a).trans ((hSum₃ v c a).symm.trans (hFlat₃ (f₃ + p₃ v) c a).symm)

run_cmd recordBoundary "ACTUAL_ORIGINAL_TWO_EXPONENT_WEAK_SOLUTIONS_AND_UNIQUENESS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalWeakCoulombLpImprovement

set_option linter.ambiguousOpen false
