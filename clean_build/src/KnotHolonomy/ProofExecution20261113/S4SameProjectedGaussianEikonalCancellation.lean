import KnotHolonomy.ProofExecution20261113.FourCoordinateProjectedDiracGaussianProduct
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedDiracPrincipalSymbol
import KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameProjectedGaussianEikonalCancellation

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B648:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f53fea08845d_B648_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B648" then
    IO.FS.withFile "B648_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def cancellationClaim : Prop :=
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
let VP := TwistedPlus E;
let VM := TwistedMinus E;
∀ n : ℕ,
  let C := EuclideanSpace ℂ (Fin n);
  let F := EuclideanSpace ℂ (Fin (n+n));
  ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
    (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (P : S4 → F →L[ℂ] F),
    (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
      let Uplus := S4LocalTwistedCharts.plusBase E a b;
      let Uminus := S4LocalTwistedCharts.minusBase E a b;
      let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
      let B := Fin 2 × Fin 2;
      let C₄ := EuclideanSpace ℂ B;
      let p := sphereMap c;
      let cp := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let cm := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let coordP := fun (y : S4) (z : TwistedPlus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C₄);
      let coordM := fun (y : S4) (z : TwistedMinus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C₄);
      let invP := fun (y : S4) (z : C₄) => ∑ j : B, z j • cp j y;
      let invM := fun (y : S4) (z : C₄) => ∑ j : B, z j • cm j y;
      let Pair := WithLp 2 (C₄ × C₄);
      let CM := C₄ →L[ℂ] C₄;
      let q := fun x : E4 => (conformalFactor x ^ 2)⁻¹;
      let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i);
      let d := fun (b₀ z : S4) => InnerProductGeometry.angle (b₀ : E5) (z : E5);
      ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM)
        (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair),
        (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
        (∀ i (x : E4) (v : C₄),
          Ac false i x v = (∑ j : B, v j • coordM (p x)
            (twistedCliffordPlus E (p x) (q x • Y i x) (cp j (p x)))) ∧
          Ac true i x v = (∑ j : B, v j • coordP (p x)
            (twistedCliffordMinus E (p x) (q x • Y i x) (cm j (p x))))) →
        ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
        (∀ x ∈ O, ∀ z w : C₄, G x (WithLp.toLp 2 (z,w)) =
          Xi (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
        (∀ x ∈ O, ∀ z w : C, H x (Xi (WithLp.toLp 2 (z,w))) =
          WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
        ∀ (p₀ : S4) (_e₀ : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E5))ᗮ) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
        let cap := {z : S4 | d p₀ z < ρ};
        cap ⊆ Set.range p →
        let φ := fun x : E4 => (d p₀ (p x)) ^ 2 / 4;
        let act := fun (s : Bool) (ψ : E4 → C₄) (x : E4) =>
          (∑ i : Fin 4, Ac s i x (fderiv ℝ ψ x (S4StereographicMetric.basis i))) + Bc s x (ψ x);
        let Dloc := fun (ψ : E4 → Pair) (x : E4) =>
          (WithLp.toLp 2
            (act true (fun y => (WithLp.ofLp (ψ y)).2) x,
             act false (fun y => (WithLp.ofLp (ψ y)).1) x) : Pair);
        let Dp := fun (f : E4 → F) (x : E4) => G x (Dloc (fun y => H y (f y)) x);
        let M := fun (x : E4) (z : F) =>
          let w := WithLp.ofLp (H x z)
          G x (WithLp.toLp 2
            (∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac true i x w.2,
             ∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) • Ac false i x w.1));
        ∀ center ∈ O ∩ p ⁻¹' cap,
          ∃ r : ℝ, 0 < r ∧
            let V := Metric.ball center r
            V ⊆ O ∩ p ⁻¹' cap ∧ ContDiffOn ℝ ∞ φ V ∧
            (∀ x ∈ V, ∀ z : F, M x (M x z) = -(φ x) • P (p x) z) ∧
            ∀ (N : ℕ) (Uj : ℕ → E4 → F),
              (∀ j ≤ N, ContDiffOn ℝ ∞ (Uj j) V) →
              (∀ j ≤ N, ∀ x ∈ V, P (p x) (Uj j x) = Uj j x) →
              let K := fun (t : ℝ) (x : E4) =>
                ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ x) / t);
              let S := fun (t : ℝ) (x : E4) =>
                ∑ j ∈ Finset.range (N + 1), (t ^ j) • Uj j x;
              let St := fun (t : ℝ) (x : E4) =>
                ∑ j ∈ Finset.range (N + 1), ((j : ℝ) * t ^ (j - 1)) • Uj j x;
              let HN := fun (t : ℝ) (x : E4) => K t x • S t x;
              ∀ (t : ℝ), 0 < t → ∀ x ∈ V,
                let T := K t x • (((-2) / t + φ x / t ^ 2) • S t x + St t x)
                let cross := M x (Dp (S t) x) + Dp (fun y => M y (S t y)) x
                P (p x) (S t x) = S t x ∧
                HasDerivAt (fun τ => HN τ x) T t ∧
                T + Dp (Dp (HN t)) x =
                  K t x • (St t x + Dp (Dp (S t)) x -
                    t⁻¹ • ((2 : ℝ) • S t x + cross))

set_option maxHeartbeats 3500000 in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem physical_gaussian_cancels_the_second_inverse_time_term_on_the_same_native_projection : cancellationClaim.{u} := by
  unfold cancellationClaim
  intro S4 E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro VP VM n C F IP IM JP JM Xi P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
    a b c Uplus Uminus O B C₄ p cp cm coordP coordM invP invM Pair CM q Y d
    Ac Bc G H hAc hBc hColumns hGSmooth hHSmooth hG hH
    p₀ e₀ ρ hρ hHalf cap hCover φ act Dloc Dp M center hc
  have hFrame :
      IsOpen O ∧
      ∃ (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair),
        ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ H O ∧
        (∀ x ∈ O, ∀ z w : C₄, G x (WithLp.toLp 2 (z,w)) =
          Xi (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) ∧
        (∀ x ∈ O, ∀ z w : C, H x (Xi (WithLp.toLp 2 (z,w))) =
          WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) ∧
        (∀ x ∈ O, ∀ v : Pair, H x (G x v) = v) ∧
        (∀ x ∈ O, ∀ v : F, G x (H x v) = P (p x) v) ∧
        (∀ x ∈ O, ∀ (z : VP (p x)) (w : VM (p x)),
          G x (WithLp.toLp 2 (coordP (p x) z,coordM (p x) w)) =
            Xi (WithLp.toLp 2 (IP (p x) z,IM (p x) w))) ∧
        ∀ x ∈ O,
          let q := (conformalFactor x ^ 2)⁻¹
          let Y := fun i : Fin 4 => nativeTangent c x (S4StereographicMetric.basis i)
          let v := fun ξ : Fin 4 → ℝ => ∑ i : Fin 4, ξ i • (q • Y i)
          let Ap := fun (i : Fin 4) (z : C₄) =>
            ∑ j : B, z j • coordM (p x)
              (twistedCliffordPlus E (p x) (q • Y i) (cp j (p x)))
          let Am := fun (i : Fin 4) (z : C₄) =>
            ∑ j : B, z j • coordP (p x)
              (twistedCliffordMinus E (p x) (q • Y i) (cm j (p x)))
          let M := fun (ξ : Fin 4 → ℝ) (z : F) =>
            let u := WithLp.ofLp (H x z)
            G x (WithLp.toLp 2
              (∑ i : Fin 4, ξ i • Am i u.2,
               ∑ i : Fin 4, ξ i • Ap i u.1))
          (∀ ξ η : Fin 4 → ℝ,
            roundInner (p x) (v ξ) (v η) = q * (∑ i : Fin 4, ξ i * η i)) ∧
          (∀ (ξ η : Fin 4 → ℝ) (z : F),
            M ξ (M η z) + M η (M ξ z) =
              ((-2 : ℂ) * (roundInner (p x) (v ξ) (v η) : ℂ)) • P (p x) z) ∧
          ∀ (ξ : Fin 4 → ℝ) (z : F),
            M ξ (M ξ z) = -(q * (∑ i : Fin 4, ξ i ^ 2) : ℝ) • P (p x) z :=
    S4NativeProjectedDiracPrincipalSymbol.same_native_projected_dirac_symbol_has_the_original_round_clifford_square
      E n IP IM JP JM Xi P hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c
  have hO : IsOpen O := hFrame.1
  let G' : E4 → Pair →L[ℂ] F := Classical.choose hFrame.2
  let H' : E4 → F →L[ℂ] Pair := Classical.choose (Classical.choose_spec hFrame.2)
  have hG' (x : E4) (hx : x ∈ O) (z w : C₄) :
      G' x (WithLp.toLp 2 (z,w)) =
        Xi (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w))) :=
    (Classical.choose_spec (Classical.choose_spec hFrame.2)).2.2.1 x hx z w
  have hH' (x : E4) (hx : x ∈ O) (z w : C) :
      H' x (Xi (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w)) :=
    (Classical.choose_spec (Classical.choose_spec hFrame.2)).2.2.2.1 x hx z w
  have hHG' (x : E4) (hx : x ∈ O) (z : Pair) : H' x (G' x z) = z :=
    (Classical.choose_spec (Classical.choose_spec hFrame.2)).2.2.2.2.1 x hx z
  have hSameG (x : E4) (hx : x ∈ O) : G x = G' x := by
    apply ContinuousLinearMap.ext
    intro z
    let w := WithLp.ofLp z
    change G x (WithLp.toLp 2 (w.1, w.2)) = G' x (WithLp.toLp 2 (w.1, w.2))
    exact (hG x hx w.1 w.2).trans (hG' x hx w.1 w.2).symm
  have hSameH (x : E4) (hx : x ∈ O) : H x = H' x := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := Xi.surjective z
    let w₀ := WithLp.ofLp w
    change H x (Xi (WithLp.toLp 2 (w₀.1, w₀.2))) = H' x (Xi (WithLp.toLp 2 (w₀.1, w₀.2)))
    exact (hH x hx w₀.1 w₀.2).trans (hH' x hx w₀.1 w₀.2).symm
  have hHG (x : E4) (hx : x ∈ O) (z : Pair) : H x (G x z) = z := by
    rw [hSameG x hx, hSameH x hx]
    exact hHG' x hx z
  run_tac do liftM (recordBoundary "ORIGINAL_CLIFFORD_FRAMES_AGREE_WITH_GIVEN_G_H")
  have hNormalData :=
    S4NativeNormalToProjectedDiracPhase.actual_round_normal_phase_transfers_to_the_physical_stereographic_symbol
      p₀ e₀ ρ hρ hHalf
  have hBranch := (Classical.choose_spec hNormalData).2.2.2.2.2 c hCover
  have hCap : IsOpen (p ⁻¹' cap) := hBranch.1
  have hφ : ContDiffOn ℝ ∞ φ (p ⁻¹' cap) :=
    (Classical.choose_spec hBranch.2.2.2.2).2.2.2.2.1
  have hEikonal (x : E4) (hx : x ∈ p ⁻¹' cap) :
      q x * (∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) ^ 2) = φ x :=
    (Classical.choose_spec hBranch.2.2.2.2).2.2.2.2.2.2 x hx
  have hMSquare (x : E4) (hx : x ∈ O ∩ p ⁻¹' cap) (z : F) :
      M x (M x z) = -(φ x) • P (p x) z := by
    have hAp (i : Fin 4) (w : C₄) :
        (∑ j : B, w j • coordM (p x)
          (twistedCliffordPlus E (p x) (q x • Y i x) (cp j (p x)))) = Ac false i x w :=
      (hColumns i x w).1.symm
    have hAm (i : Fin 4) (w : C₄) :
        (∑ j : B, w j • coordP (p x)
          (twistedCliffordMinus E (p x) (q x • Y i x) (cm j (p x)))) = Ac true i x w :=
      (hColumns i x w).2.symm
    let ξ (i : Fin 4) := fderiv ℝ φ x (S4StereographicMetric.basis i)
    let symbol (w : F) : F :=
      let u := WithLp.ofLp (H' x w)
      G' x (WithLp.toLp 2
        (∑ i : Fin 4, ξ i • (∑ j : B, u.2 j • coordP (p x)
          (twistedCliffordMinus E (p x) (q x • Y i x) (cm j (p x)))),
         ∑ i : Fin 4, ξ i • (∑ j : B, u.1 j • coordM (p x)
          (twistedCliffordPlus E (p x) (q x • Y i x) (cp j (p x))))))
    have hSquare : symbol (symbol z) = -(q x * (∑ i : Fin 4, ξ i ^ 2)) • P (p x) z :=
      ((Classical.choose_spec (Classical.choose_spec hFrame.2)).2.2.2.2.2.2.2 x hx.1).2.2 ξ z
    dsimp only [symbol] at hSquare
    simp_rw [← hSameG x hx.1, ← hSameH x hx.1, hAp, hAm] at hSquare
    change M x (M x z) =
      -(q x * (∑ i : Fin 4, fderiv ℝ φ x (S4StereographicMetric.basis i) ^ 2)) • P (p x) z at hSquare
    rwa [hEikonal x hx.2] at hSquare
  run_tac do liftM (recordBoundary "EXACT_PHYSICAL_PHASE_AND_SAME_PRINCIPAL_SQUARE")
  have hOpen : IsOpen (O ∩ p ⁻¹' cap) := hO.inter hCap
  let ballData := Metric.isOpen_iff.mp hOpen center hc
  let R : ℝ := Classical.choose ballData
  have hR : 0 < R := (Classical.choose_spec ballData).1
  let W : Set E4 := Metric.ball center R
  have hRO : W ⊆ O ∩ p ⁻¹' cap := (Classical.choose_spec ballData).2
  have hWO : W ⊆ O := fun x hx => (hRO hx).1
  let wordOnColumns (word : List (Fin 4)) (f : E4 → C₄) :=
    word.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
  let wordOnAmbient (word : List (Fin 4)) (f : E4 → F) :=
    word.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
  let emptyEigenvalue : Empty → ℝ := Empty.elim
  let symbol (f : E4 → ℝ) (x : E4) (z : F) : F :=
    let w := WithLp.ofLp (H x z)
    G x (WithLp.toLp 2
      (∑ i : Fin 4, fderiv ℝ f x (S4StereographicMetric.basis i) • Ac true i x w.2,
       ∑ i : Fin 4, fderiv ℝ f x (S4StereographicMetric.basis i) • Ac false i x w.1))
  have hProduct :
      ∃ r : ℝ, 0 < r ∧ r < R ∧
        let V := Metric.ball center r;
        (∀ (v : Empty → Bool → E4 → C₄),
          (∀ j s, ContDiffOn ℝ ∞ (v j s) W) →
          (∀ j s x, x ∈ W → act s (v j s) x = (emptyEigenvalue j : ℂ) • v j (Bool.not s) x) →
          (∀ k : ℕ, ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
            ∀ (word : List (Fin 4)), word.length ≤ k → ∀ j s x, x ∈ W →
              ‖wordOnColumns word (v j s) x‖ ≤ K * (1 + |emptyEigenvalue j|) ^ m) →
          let e := fun (j : Empty) (x : E4) =>
            G x (WithLp.toLp 2 (v j false x, v j true x));
          (∀ j, ContDiffOn ℝ ∞ (e j) V) ∧
          (∀ j x, x ∈ V → G x (H x (e j x)) = e j x) ∧
          (∀ j x, x ∈ V → Dp (e j) x = (emptyEigenvalue j : ℂ) • e j x ∧
            Dp (Dp (e j)) x = (((emptyEigenvalue j) ^ 2 : ℝ) : ℂ) • e j x) ∧
          ∀ k : ℕ, ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
            ∀ (word : List (Fin 4)), word.length ≤ k → ∀ j x, x ∈ V →
              ‖wordOnAmbient word (e j) x‖ ≤ K * (1 + |emptyEigenvalue j|) ^ m) ∧
        (∀ (v : E4 → F), ContDiffOn ℝ ∞ v V → ContDiffOn ℝ ∞ (Dp v) V) ∧
        (∀ (f : E4 → ℝ) (v : E4 → F), ContDiffOn ℝ ∞ f V →
          ContDiffOn ℝ ∞ v V → ∀ x ∈ V,
          Dp (fun z => f z • v z) x = f x • Dp v x + symbol f x (v x)) ∧
        ∀ (φ : E4 → ℝ), ContDiffOn ℝ ∞ φ V →
          ∀ (N : ℕ) (Uj : ℕ → E4 → F),
            (∀ j ≤ N, ContDiffOn ℝ ∞ (Uj j) V) →
            let K := fun (t : ℝ) (x : E4) =>
              ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ x) / t)
            let S := fun (t : ℝ) (x : E4) =>
              ∑ j ∈ Finset.range (N + 1), (t ^ j) • Uj j x
            let St := fun (t : ℝ) (x : E4) =>
              ∑ j ∈ Finset.range (N + 1), ((j : ℝ) * t ^ (j - 1)) • Uj j x
            let HN := fun (t : ℝ) (x : E4) => K t x • S t x
            ∀ (t : ℝ), 0 < t → ∀ x ∈ V,
              let T := K t x •
                (((-2) / t + φ x / t ^ 2) • S t x + St t x)
              let M := fun x => symbol φ x
              let cross := M x (Dp (S t) x) + Dp (fun y => M y (S t y)) x
              HasDerivAt (fun τ => HN τ x) T t ∧
              T + Dp (Dp (HN t)) x =
                K t x •
                  (St t x + Dp (Dp (S t)) x -
                    t⁻¹ • ((2 : ℝ) • S t x + cross) +
                    (t ^ 2)⁻¹ • (φ x • S t x + M x (M x (S t x)))) :=
    FourCoordinateProjectedDiracGaussianProduct.same_projected_native_dirac_has_exact_gaussian_product_and_heat_residual.{0}
      Empty emptyEigenvalue (n + n) center R hR Ac Bc
      (fun s i => (hAc s i).mono hWO) (fun s => (hBc s).mono hWO)
      G H (hGSmooth.mono hWO) (hHSmooth.mono hWO) (fun x hx => hHG x (hWO hx))
  let r : ℝ := Classical.choose hProduct
  have hr : 0 < r := (Classical.choose_spec hProduct).1
  have hrR : r < R := (Classical.choose_spec hProduct).2.1
  let V : Set E4 := Metric.ball center r
  have hV : V ⊆ O ∩ p ⁻¹' cap := (Metric.ball_subset_ball hrR.le).trans hRO
  have hφV : ContDiffOn ℝ ∞ φ V := hφ.mono (fun x hx => (hV hx).2)
  let Tail (V : Set E4) : Prop :=
    ∀ (N : ℕ) (Uj : ℕ → E4 → F),
      (∀ j ≤ N, ContDiffOn ℝ ∞ (Uj j) V) →
      (∀ j ≤ N, ∀ x ∈ V, P (p x) (Uj j x) = Uj j x) →
      let K := fun (t : ℝ) (x : E4) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ x) / t);
      let S := fun (t : ℝ) (x : E4) =>
        ∑ j ∈ Finset.range (N + 1), (t ^ j) • Uj j x;
      let St := fun (t : ℝ) (x : E4) =>
        ∑ j ∈ Finset.range (N + 1), ((j : ℝ) * t ^ (j - 1)) • Uj j x;
      let HN := fun (t : ℝ) (x : E4) => K t x • S t x;
      ∀ (t : ℝ), 0 < t → ∀ x ∈ V,
        let T := K t x • (((-2) / t + φ x / t ^ 2) • S t x + St t x)
        let cross := M x (Dp (S t) x) + Dp (fun y => M y (S t y)) x
        P (p x) (S t x) = S t x ∧
        HasDerivAt (fun τ => HN τ x) T t ∧
        T + Dp (Dp (HN t)) x =
          K t x • (St t x + Dp (Dp (S t)) x -
            t⁻¹ • ((2 : ℝ) • S t x + cross))
  run_tac do liftM (recordBoundary "ORIGINAL_PROJECTED_GAUSSIAN_PRODUCT_ON_ACTUAL_SMALL_BALL")
  have hTail : Tail V := by
    dsimp (config := { zeta := false }) only [Tail]
    intro N Uj hUj hUFixed K S St HN t ht x hx T cross
    have hSFixed : P (p x) (S t x) = S t x := by
      change ((P (p x)).restrictScalars ℝ)
        (∑ j ∈ Finset.range (N + 1), (t ^ j) • Uj j x) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
      change (t ^ j) • P (p x) (Uj j x) = (t ^ j) • Uj j x
      rw [hUFixed j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x hx]
    have hFull : HasDerivAt (fun τ => HN τ x) T t ∧
        T + Dp (Dp (HN t)) x = K t x •
          (St t x + Dp (Dp (S t)) x - t⁻¹ • ((2 : ℝ) • S t x + cross) +
            (t ^ 2)⁻¹ • (φ x • S t x + M x (M x (S t x)))) :=
      (Classical.choose_spec hProduct).2.2.2.2.2 φ hφV N Uj hUj t ht x hx
    apply And.intro hSFixed
    apply And.intro hFull.1
    have hLeading : φ x • S t x + M x (M x (S t x)) = 0 := by
      rw [hMSquare x (hV hx), hSFixed, neg_smul, add_neg_cancel]
    rw [hFull.2, hLeading, smul_zero, add_zero]
  run_tac do liftM (recordBoundary "FINITE_PROJECTED_SERIES_CANCELLATION")
  let Result (r : ℝ) : Prop :=
    0 < r ∧
      let V := Metric.ball center r
      V ⊆ O ∩ p ⁻¹' cap ∧ ContDiffOn ℝ ∞ φ V ∧
        (∀ x ∈ V, ∀ z : F, M x (M x z) = -(φ x) • P (p x) z) ∧ Tail V
  have hResult : Result r :=
    ⟨hr, hV, hφV, fun x hx => hMSquare x (hV hx), hTail⟩
  change ∃ r : ℝ, Result r
  exact Exists.intro (p := Result) r hResult

run_cmd recordBoundary "EXACT_SAME_PROJECTION_GAUSSIAN_LEADING_TERM_CANCELLED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameProjectedGaussianEikonalCancellation
