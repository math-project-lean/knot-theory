import KnotHolonomy.ProofExecution20261113.OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
import KnotHolonomy.ProofExecution20261113.NativeSU2ConnectionFromSameFundamentalCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap

noncomputable section
open Set Matrix Manifold Bundle TopologicalSpace
open scoped _root_.Topology ContDiff Manifold Bundle InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalProjectionFramesCarryTheirActualNativeConnection

universe u v

open KnotHolonomy.FullContracts20261013.ASDSectors (NativeSU2Bundle SU2Model)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (AmbientMatrix FrameColumn ActualCocycle)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (quaternionicConj)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames (NativeProjectionFrame)
open OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
  (NativeRealizationOfProjectionFrames AmbientFiber ambientRead frameEmbed frameRead)

abbrev ChartForms (Ω : Opens E4) (J : Type v) :=
  J → Fin 2 → Fin 2 → (x : Ω) → TangentSpace (𝓡 4) x →L[ℝ] ℂ

def chartForm {Ω : Opens E4} {J : Type v} (a : ChartForms Ω J) (i : J)
    (x : Ω) (w : TangentSpace (𝓡 4) x) : Matrix2 :=
  Matrix.of (fun p q : Fin 2 => a i p q x w)

def matrixDerivative {Ω : Opens E4} (g : Ω → Matrix2) (x : Ω)
    (w : TangentSpace (𝓡 4) x) : Matrix2 :=
  Matrix.of (fun p q : Fin 2 => mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => g y p q) x w)

def SmoothRows {Ω : Opens E4} {J : Type v} (U : J → Set Ω) (a : ChartForms Ω J) : Prop :=
  ∀ (i : J) (p q : Fin 2), ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
    (fun x : Ω => (⟨x, a i p q x⟩ :
      Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun y : Ω => TangentSpace (𝓡 4) y →L[ℝ] ℂ))) (U i)

def SmoothGaugeOn {Ω : Opens E4} {J : Type v} (U : J → Set Ω) (k : J → Ω → SU2) : Prop :=
  ∀ (i : J) (p q : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
    (fun x => (k i x : Matrix2) p q) (U i)

def GaugeEquation {Ω : Opens E4} {J : Type v} (U : J → Set Ω)
    (h : J → J → Ω → Matrix2) (a : ChartForms Ω J) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → ∀ w : TangentSpace (𝓡 4) x,
    matrixDerivative (h i j) x w = h i j x * chartForm a j x w - chartForm a i x w * h i j x

def gaugeTransportRow {Ω : Opens E4} (k : Ω → SU2) (x : Ω) (w : TangentSpace (𝓡 4) x)
    (A : Matrix2) : Matrix2 :=
  ((k x : Matrix2) * A - matrixDerivative (fun y => (k y : Matrix2)) x w) *
    (↑((k x)⁻¹ : SU2) : Matrix2)

def gaugeTransportTransition {Ω : Opens E4} {J : Type v}
    (k : J → Ω → SU2) (h : J → J → Ω → Matrix2) (i j : J) (x : Ω) : Matrix2 :=
  (k i x : Matrix2) * h i j x * (↑((k j x)⁻¹ : SU2) : Matrix2)

def sectionCoordinateDerivative {Ω : Opens E4} (σ : Ω → SU2Model) (x : Ω)
    (w : TangentSpace (𝓡 4) x) : SU2Model :=
  @mfderiv ℝ _ E4 _ _ E4 _ (𝓡 4) Ω _ _
    SU2Model _ _ SU2Model _ 𝓘(ℝ, SU2Model) SU2Model _ (chartedSpaceSelf SU2Model) σ x w

def nativeRealizedConnection {I : Type u} [Fintype I] [DecidableEq I] {J : Type v}
    (Ω : Opens E4) (O : J → Set E4) (P : E4 → AmbientMatrix I) (F : J → E4 → FrameColumn I)
    (h : J → J → E4 → SU2) (indexAt : Ω → J) (a : ChartForms Ω J) : Prop :=
  ∃ N : NativeSU2Bundle.{0} Ω,
    NativeRealizationOfProjectionFrames Ω O P F h indexAt N ∧
    ∃ (Z : VectorBundleCore ℝ Ω SU2Model J) (sm : Z.IsContMDiff (𝓡 4) ∞),
      N.Fiber = Z.Fiber ∧ HEq N.totalTopology Z.toTopologicalSpace ∧
      HEq N.fiberBundle Z.fiberBundle ∧ HEq N.realVectorBundle Z.vectorBundle ∧
      Z.baseSet = (fun i => Subtype.val ⁻¹' O i) ∧ Z.indexAt = indexAt ∧
      (∀ i j (x : Ω) z, Z.coordChange i j x z = Matrix.toEuclideanLin (h j i x : Matrix2) z) ∧
      letI : Z.IsContMDiff (𝓡 4) ∞ := sm
      letI : ∀ x : Ω, NormedAddCommGroup (Z.Fiber x) :=
        fun _ => inferInstanceAs (NormedAddCommGroup SU2Model)
      letI : ∀ x : Ω, NormedSpace ℝ (Z.Fiber x) :=
        fun _ => inferInstanceAs (NormedSpace ℝ SU2Model)
      ∃ (A : CovariantDerivative (𝓡 4) SU2Model N.Fiber)
        (AZ : CovariantDerivative (𝓡 4) SU2Model Z.Fiber),
        HEq A AZ ∧ CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
        CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
        (∀ (f : Ω → ℂ) (σ : (x : Ω) → N.Fiber x),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
            (fun x : Ω => Bundle.TotalSpace.mk' SU2Model x (σ x)) →
          ∀ (x : Ω) (w : TangentSpace (𝓡 4) x),
            A (fun y => f y • σ y) x w = f x • A σ x w + (mvfderiv (𝓡 4) f x w) • σ x) ∧
        ∀ (i : J) (σ : (x : Ω) → Z.Fiber x) (x : Ω), (x : E4) ∈ O i →
          MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
            (fun y : Ω => (⟨y, σ y⟩ : Z.TotalSpace)) x →
          ∀ w : TangentSpace (𝓡 4) x,
            ((Z.localTriv i) (⟨x, AZ σ x w⟩ : Z.TotalSpace)).2 =
              sectionCoordinateDerivative
                (fun y : Ω => ((Z.localTriv i) (⟨y, σ y⟩ : Z.TotalSpace)).2) x w +
                Matrix.toEuclideanLin (chartForm a i x w)
                  (((Z.localTriv i) (⟨x, σ x⟩ : Z.TotalSpace)).2)


open Filter
open scoped BigOperators
open OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
  (the_actual_open_restriction_of_smooth_overlap_has_its_manifold_entries)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (the_actual_projection_frames_read_their_literal_su2_overlap)

private theorem su2_mul_inverse (g : SU2) :
    (g : Matrix2) * (↑(g⁻¹) : Matrix2) = 1 :=
  congrArg (fun a : SU2 => (a : Matrix2)) (mul_inv_cancel g)

private theorem su2_inverse_mul (g : SU2) :
    (↑(g⁻¹) : Matrix2) * (g : Matrix2) = 1 :=
  congrArg (fun a : SU2 => (a : Matrix2)) (inv_mul_cancel g)

private theorem su2_inverse_eq_adjoint (g : SU2) :
    (↑(g⁻¹) : Matrix2) = (g : Matrix2)ᴴ := by
  have h : (g : Matrix2) * (g : Matrix2)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  calc
    _ = (↑(g⁻¹) : Matrix2) * ((g : Matrix2) * (g : Matrix2)ᴴ) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, su2_inverse_mul, one_mul]

private theorem smooth_inverse_entries {Ω : Opens E4} {U : Set Ω} {k : Ω → SU2}
    (hk : ∀ p q : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun x => (k x : Matrix2) p q) U) (p q : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => (↑(k x)⁻¹ : Matrix2) p q) U := by
  have hConj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Complex.conjCLE : ℂ → ℂ) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff
  exact (hConj.comp_contMDiffOn (hk q p)).congr (fun x _ => by
    rw [su2_inverse_eq_adjoint]; rfl)

private theorem derivative_congr {Ω : Opens E4} {U : Set Ω} {x : Ω}
    (hU : IsOpen U) (hx : x ∈ U) {f g : Ω → Matrix2}
    (hfg : Set.EqOn f g U) (w : TangentSpace (𝓡 4) x) :
    matrixDerivative f x w = matrixDerivative g x w := by
  ext p q
  have h : (fun y => f y p q) =ᶠ[𝓝 x] (fun y => g y p q) :=
    Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => congrArg (fun B : Matrix2 => B p q) (hfg hy))
  exact congrArg (fun L : E4 →L[ℝ] ℂ => L w)
    (h.mfderiv_eq (I := (𝓡 4)) (I' := 𝓘(ℝ, ℂ)))

private theorem derivative_const {Ω : Opens E4} (A : Matrix2) (x : Ω)
    (w : TangentSpace (𝓡 4) x) :
    matrixDerivative (fun _ => A) x w = 0 := by
  ext p q
  change mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun _ : Ω => A p q) x w = 0
  rw [mfderiv_const]; rfl

private theorem derivative_mul {Ω : Opens E4} {x : Ω} {f g : Ω → Matrix2}
    (hf : ∀ p q : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => f y p q) x)
    (hg : ∀ p q : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => g y p q) x)
    (w : TangentSpace (𝓡 4) x) :
    matrixDerivative (fun y => f y * g y) x w =
      matrixDerivative f x w * g x + f x * matrixDerivative g x w := by
  ext p q
  have h₀ := (hf p 0).hasMFDerivAt.mul (hg 0 q).hasMFDerivAt
  have h₁ := (hf p 1).hasMFDerivAt.mul (hg 1 q).hasMFDerivAt
  have h := (h₀.add h₁).mfderiv
  change mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (f y * g y) p q) x w = _
  have hFun : (fun y => (f y * g y) p q) =
      ((fun y => f y p 0) * (fun y => g y 0 q)) + ((fun y => f y p 1) * (fun y => g y 1 q)) := by
    funext y
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  rw [hFun, h]
  change f x p 0 * matrixDerivative g x w 0 q + g x 0 q * matrixDerivative f x w p 0 +
    (f x p 1 * matrixDerivative g x w 1 q + g x 1 q * matrixDerivative f x w p 1) = _
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem differentiable_entries {Ω : Opens E4} {U : Set Ω} {x : Ω}
    {f : Ω → Matrix2} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ p q : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => f y p q) U) :
    ∀ p q : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => f y p q) x :=
  fun p q => ((hf p q).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)

private theorem differentiable_entry_mul {Ω : Opens E4} {x : Ω} {f g : Ω → Matrix2}
    (hf : ∀ p q : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => f y p q) x)
    (hg : ∀ p q : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => g y p q) x)
    (p q : Fin 2) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (f y * g y) p q) x := by
  have hd := ((hf p 0).mul (hg 0 q)).add ((hf p 1).mul (hg 1 q))
  change MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ)
    (fun y => f y p 0 * g y 0 q + f y p 1 * g y 1 q) x at hd
  simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hd

theorem the_actual_chosen_projection_cocycle_supplies_its_smooth_atlas
    (Ω : Opens E4) (J : Type v) (O : J → Set E4) (h : J → J → E4 → SU2)
    (indexAt : Ω → J) :
    let U := fun i => Subtype.val ⁻¹' O i
    let g := fun i j (x : Ω) => (h i j x : Matrix2)
    (∀ i, IsOpen (O i)) → (∀ x : Ω, (x : E4) ∈ O (indexAt x)) → ActualCocycle O h →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
    (∀ i, IsOpen (U i)) ∧ (∀ x, x ∈ U (indexAt x)) ∧
    (∀ i x, x ∈ U i → g i i x = 1) ∧
    (∀ i j l x, x ∈ U i → x ∈ U j → x ∈ U l → g i j x * g j l x = g i l x) ∧
    (∀ i j (p q : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun x => g i j x p q) (U i ∩ U j)) ∧
    ∀ i j x, x ∈ U i → x ∈ U j → g i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro U g hOpen hIndex hCocycle hSmooth
  refine ⟨fun i => (hOpen i).preimage continuous_subtype_val, hIndex, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    exact congrArg (fun a : SU2 => (a : Matrix2)) (hCocycle.1 i x hx)
  · intro i j l x hi hj hl
    exact congrArg (fun a : SU2 => (a : Matrix2)) (hCocycle.2 i j l x hi hj hl)
  · intro i j p q
    simpa only [U, Set.preimage_inter] using
      the_actual_open_restriction_of_smooth_overlap_has_its_manifold_entries Ω
        (O i ∩ O j) (fun x => (h i j x : Matrix2)) (hSmooth i j) p q
  · intro i j x _ _
    exact (h i j x).property

theorem the_actual_smooth_unitary_gauge_has_its_inverse_derivative
    (Ω : Opens E4) (U : Set Ω) (k : Ω → SU2) :
    IsOpen U →
    (∀ p q : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => (k x : Matrix2) p q) U) →
    ∀ x ∈ U, ∀ w : TangentSpace (𝓡 4) x,
      matrixDerivative (fun y => (↑((k y)⁻¹ : SU2) : Matrix2)) x w =
        -((↑((k x)⁻¹ : SU2) : Matrix2) * matrixDerivative (fun y => (k y : Matrix2)) x w *
          (↑((k x)⁻¹ : SU2) : Matrix2)) := by
  intro hU hk x hx w
  let f : Ω → Matrix2 := fun y => k y
  let g : Ω → Matrix2 := fun y => (↑((k y)⁻¹ : SU2) : Matrix2)
  have hz := derivative_congr hU hx
    (f := fun y => f y * g y) (g := fun _ => 1) (fun y _ => su2_mul_inverse (k y)) w
  rw [derivative_const, derivative_mul (differentiable_entries hU hx hk)
    (differentiable_entries hU hx (smooth_inverse_entries hk))] at hz
  change matrixDerivative g x w = -(g x * matrixDerivative f x w * g x)
  have hinv : g x * f x = 1 := su2_inverse_mul (k x)
  have h := congrArg (fun A : Matrix2 => g x * A) hz
  rw [mul_zero, mul_add, ← mul_assoc (g x) (f x), hinv, one_mul] at h
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  simpa only [mul_assoc] using h

theorem the_actual_smooth_gauge_product_has_its_three_ordered_derivatives
    (Ω : Opens E4) (J : Type v) (U : J → Set Ω) (k : J → Ω → SU2)
    (h : J → J → Ω → Matrix2) :
    (∀ i, IsOpen (U i)) → SmoothGaugeOn U k →
    (∀ i j (p q : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun x => h i j x p q) (U i ∩ U j)) →
    ∀ i j x, x ∈ U i → x ∈ U j → ∀ w : TangentSpace (𝓡 4) x,
      let rhs := (↑((k j x)⁻¹ : SU2) : Matrix2)
      matrixDerivative (gaugeTransportTransition k h i j) x w =
        matrixDerivative (fun y => (k i y : Matrix2)) x w * h i j x * rhs +
        (k i x : Matrix2) * matrixDerivative (h i j) x w * rhs +
        (k i x : Matrix2) * h i j x *
          matrixDerivative (fun y => (↑((k j y)⁻¹ : SU2) : Matrix2)) x w := by
  intro hU hk hh i j x hi hj w
  have hki := differentiable_entries (hU i) hi (hk i)
  have hkj := differentiable_entries (hU j) hj (smooth_inverse_entries (hk j))
  have hij := differentiable_entries ((hU i).inter (hU j)) ⟨hi, hj⟩ (hh i j)
  unfold gaugeTransportTransition
  change matrixDerivative (fun y => (k i y : Matrix2) * h i j y * (↑((k j y)⁻¹ : SU2) : Matrix2)) x w = _
  rw [derivative_mul (differentiable_entry_mul hki hij) hkj, derivative_mul hki hij, add_mul]

private theorem transport_overlap_algebra {R : Type*} [Ring R]
    (K L H Kinv Linv Di Dj Ai Aj : R) (hi : Kinv * K = 1) (hj : Linv * L = 1) :
    Di * H * Linv + K * (H * Aj - Ai * H) * Linv + K * H * -(Linv * Dj * Linv) =
      (K * H * Linv) * ((L * Aj - Dj) * Linv) -
        ((K * Ai - Di) * Kinv) * (K * H * Linv) := by
  symm
  calc
    _ = K * H * (Linv * L) * Aj * Linv - K * H * Linv * Dj * Linv -
        K * Ai * (Kinv * K) * H * Linv + Di * (Kinv * K) * H * Linv := by noncomm_ring
    _ = _ := by rw [hi, hj]; noncomm_ring

theorem the_actual_smooth_gauge_connection_keeps_its_overlap_equation
    (Ω : Opens E4) (J : Type v) (U : J → Set Ω) (k : J → Ω → SU2)
    (h h' : J → J → Ω → Matrix2) (a b : ChartForms Ω J) :
    (∀ i, IsOpen (U i)) → SmoothGaugeOn U k →
    (∀ i j (p q : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun x => h i j x p q) (U i ∩ U j)) →
    GaugeEquation U h a →
    (∀ i j x, x ∈ U i → x ∈ U j → h' i j x = gaugeTransportTransition k h i j x) →
    (∀ i x, x ∈ U i → ∀ w : TangentSpace (𝓡 4) x,
      chartForm b i x w = gaugeTransportRow (k i) x w (chartForm a i x w)) →
    GaugeEquation U h' b := by
  intro hU hk hh ha h'val hb i j x hi hj w
  have hd := derivative_congr ((hU i).inter (hU j)) ⟨hi, hj⟩
    (fun y hy => h'val i j y hy.1 hy.2) w
  rw [hd, the_actual_smooth_gauge_product_has_its_three_ordered_derivatives
    Ω J U k h hU hk hh i j x hi hj w, ha i j x hi hj w,
    the_actual_smooth_unitary_gauge_has_its_inverse_derivative Ω (U j) (k j) (hU j) (hk j) x hj w,
    h'val i j x hi hj, hb i x hi w, hb j x hj w]
  exact transport_overlap_algebra _ _ _ _ _ _ _ _ _ (su2_inverse_mul (k i x)) (su2_inverse_mul (k j x))

theorem the_actual_smooth_gauge_forward_and_back_read_the_same_forms
    (Ω : Opens E4) (U : Set Ω) (k : Ω → SU2) :
    IsOpen U →
    (∀ p q : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => (k x : Matrix2) p q) U) →
    ∀ x ∈ U, ∀ (w : TangentSpace (𝓡 4) x) (A : Matrix2),
      gaugeTransportRow (fun y => (k y)⁻¹) x w (gaugeTransportRow k x w A) = A := by
  intro hU hk x hx w A
  simp only [gaugeTransportRow, inv_inv,
    the_actual_smooth_unitary_gauge_has_its_inverse_derivative Ω U k hU hk x hx w]
  let K : Matrix2 := k x
  let L : Matrix2 := (↑((k x)⁻¹ : SU2) : Matrix2)
  let D := matrixDerivative (fun y => (k y : Matrix2)) x w
  change (L * ((K * A - D) * L) - -(L * D * L)) * K = A
  calc
    _ = (L * K) * A * (L * K) := by noncomm_ring
    _ = A := by rw [show L * K = 1 from su2_inverse_mul (k x), one_mul, mul_one]

theorem the_actual_smooth_gauge_difference_has_only_its_tensorial_term
    (Ω : Opens E4) (k : Ω → SU2) (x : Ω) (w : TangentSpace (𝓡 4) x) (A B : Matrix2) :
    gaugeTransportRow k x w A - gaugeTransportRow k x w B =
      (k x : Matrix2) * (A - B) * (↑((k x)⁻¹ : SU2) : Matrix2) := by
  unfold gaugeTransportRow
  noncomm_ring

theorem the_actual_smooth_connection_difference_keeps_its_original_overlap_conjugacy
    (Ω : Opens E4) (J : Type v) (U : J → Set Ω) (h : J → J → Ω → SU2)
    (a b : ChartForms Ω J) :
    GaugeEquation U (fun i j x => (h i j x : Matrix2)) a →
    GaugeEquation U (fun i j x => (h i j x : Matrix2)) b →
    ∀ i j x, x ∈ U i → x ∈ U j → ∀ w : TangentSpace (𝓡 4) x,
      chartForm a i x w - chartForm b i x w =
        (h i j x : Matrix2) * (chartForm a j x w - chartForm b j x w) *
          (↑((h i j x)⁻¹ : SU2) : Matrix2) := by
  intro ha hb i j x hi hj w
  let H : Matrix2 := h i j x
  let Hi : Matrix2 := (↑((h i j x)⁻¹ : SU2) : Matrix2)
  have hChange : H * chartForm a j x w - chartForm a i x w * H =
      H * chartForm b j x w - chartForm b i x w * H :=
    (ha i j x hi hj w).symm.trans (hb i j x hi hj w)
  have hRight : (chartForm a i x w - chartForm b i x w) * H =
      H * (chartForm a j x w - chartForm b j x w) := by
    rw [sub_mul, mul_sub]
    exact (sub_eq_sub_iff_sub_eq_sub.mp hChange).symm
  have hResult := congrArg (fun B : Matrix2 => B * Hi) hRight
  change (chartForm a i x w - chartForm b i x w) * H * Hi = _ at hResult
  rw [mul_assoc, show H * Hi = 1 from su2_mul_inverse (h i j x), mul_one] at hResult
  exact hResult


open OriginalAmbientCoulombProjectionHasItsSmoothComparison
  (the_actual_quaternionic_conjugation_is_its_real_isometric_involution)
open OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
  (the_actual_frame_embedding_is_its_original_hermitian_isometry
   the_actual_frame_reads_its_own_projection_image_with_both_inverses
   the_actual_frame_switch_has_its_exact_original_coordinate_orientation)
open NativeSU2ConnectionFromSameFundamentalCocycle (same_fundamental_cocycle_builds_native_SU2_connection)

private theorem projection_fixes_frame {I : Type u} [Fintype I] [DecidableEq I]
    {P : AmbientMatrix I} {F : FrameColumn I} (hF : NativeProjectionFrame P F) : P * F = F := by
  rw [← hF.2.1, Matrix.mul_assoc, hF.1, Matrix.mul_one]

private theorem polar_image_frame {I : Type u} [Fintype I] [DecidableEq I]
    {P Q V : AmbientMatrix I} {F : FrameColumn I} (hF : NativeProjectionFrame P F)
    (hVstar : Vᴴ * V = P) (hVV : V * Vᴴ = Q) (hVP : V * P = V)
    (hVq : quaternionicConj V = V) : NativeProjectionFrame Q (V * F) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Fᴴ, ← Matrix.mul_assoc Vᴴ, hVstar,
      projection_fixes_frame hF, hF.1]
  · calc
      _ = V * (F * Fᴴ) * Vᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = Q := by rw [hF.2.1, hVP, hVV]
  · intro z
    have hAct := (the_actual_quaternionic_conjugation_is_its_real_isometric_involution I).2.2.2.2 V
    rw [← Matrix.mulVec_mulVec, hF.2.2, hAct.mp hVq, Matrix.mulVec_mulVec]

private theorem frame_mul_change {I : Type u} [Fintype I] [DecidableEq I]
    {P : AmbientMatrix I} {F G : FrameColumn I}
    (hF : NativeProjectionFrame P F) (hG : NativeProjectionFrame P G) :
    F * (Fᴴ * G) = G := by
  rw [← Matrix.mul_assoc, hF.2.1, projection_fixes_frame hG]

private theorem frame_action_mul {m n l : Type*} [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix n l ℂ)
    (v : EuclideanSpace ℂ l) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) :=
  congrArg (fun L : EuclideanSpace ℂ l →ₗ[ℂ] EuclideanSpace ℂ m => L v)
    (Matrix.toLpLin_mul_same (p := 2) A B)

theorem the_actual_polar_frames_read_the_same_fundamental_gauge
    (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (O : J → Set E4) (P Q V : E4 → AmbientMatrix I) (F G : J → E4 → FrameColumn I)
    (h h' : J → J → E4 → SU2) :
    (∀ i x, x ∈ O i → NativeProjectionFrame (P x) (F i x) ∧ NativeProjectionFrame (Q x) (G i x)) →
    (∀ i x, x ∈ O i → (V x)ᴴ * V x = P x ∧ V x * (V x)ᴴ = Q x ∧
      Q x * V x = V x ∧ V x * P x = V x ∧ quaternionicConj (V x) = V x) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      (h i j x : Matrix2) = (F i x)ᴴ * F j x ∧ (h' i j x : Matrix2) = (G i x)ᴴ * G j x) →
    ∃ k : J → E4 → SU2,
      (∀ i x, x ∈ O i → (k i x : Matrix2) = (G i x)ᴴ * (V x * F i x) ∧
        ∀ z, frameEmbed (G i x) (Matrix.toEuclideanLin (k i x : Matrix2) z) =
          ambientRead (V x) (frameEmbed (F i x) z)) ∧
      ∀ i j x, x ∈ O i → x ∈ O j → h' i j x = k i x * h i j x * (k j x)⁻¹ := by
  intro hFrames hV hOverlap
  classical
  have hRead (i : J) (x : E4) (hx : x ∈ O i) :
      ∃ k : SU2, (k : Matrix2) = (G i x)ᴴ * (V x * F i x) ∧
        G i x * (k : Matrix2) = V x * F i x := by
    have hv := hV i x hx
    have hVF := polar_image_frame (hFrames i x hx).1 hv.1 hv.2.1 hv.2.2.2.1 hv.2.2.2.2
    obtain ⟨k, hValue, _⟩ := the_actual_projection_frames_read_their_literal_su2_overlap
      I (Q x) (G i x) (V x * F i x) (hFrames i x hx).2 hVF
    exact ⟨k, hValue⟩
  let k (i : J) (x : E4) : SU2 := if hx : x ∈ O i then (hRead i x hx).choose else 1
  have hReadValue (i : J) (x : E4) (hx : x ∈ O i) :
      (k i x : Matrix2) = (G i x)ᴴ * (V x * F i x) ∧
        G i x * (k i x : Matrix2) = V x * F i x := by
    unfold k
    rw [dite_eq_left hx]
    exact (hRead i x hx).choose_spec
  refine ⟨k, ?_, ?_⟩
  · intro i x hx
    refine ⟨(hReadValue i x hx).1, fun z => ?_⟩
    change Matrix.toEuclideanLin (G i x) (Matrix.toEuclideanLin (k i x : Matrix2) z) =
      Matrix.toEuclideanLin (V x) (Matrix.toEuclideanLin (F i x) z)
    rw [← frame_action_mul, ← frame_action_mul, (hReadValue i x hx).2]
  · intro i j x hi hj
    have hF : F i x * (h i j x : Matrix2) = F j x := by
      rw [(hOverlap i j x hi hj).1]
      exact frame_mul_change (hFrames i x hi).1 (hFrames j x hj).1
    have hG : G i x * (h' i j x : Matrix2) = G j x := by
      rw [(hOverlap i j x hi hj).2]
      exact frame_mul_change (hFrames i x hi).2 (hFrames j x hj).2
    have hSame : G i x * ((h' i j x : Matrix2) * (k j x : Matrix2)) =
        G i x * ((k i x : Matrix2) * (h i j x : Matrix2)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, (hReadValue j x hj).2,
        (hReadValue i x hi).2, Matrix.mul_assoc, hF]
    have hCoeff := congrArg (fun F' : FrameColumn I => (G i x)ᴴ * F') hSame
    simp only [← Matrix.mul_assoc, (hFrames i x hi).2.1, Matrix.one_mul] at hCoeff
    have hGroup : h' i j x * k j x = k i x * h i j x := Subtype.ext hCoeff
    calc
      h' i j x = (h' i j x * k j x) * (k j x)⁻¹ := by group
      _ = _ := by rw [hGroup]

theorem the_actual_smooth_projection_frames_keep_their_same_native_connection
    (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (Ω : Opens E4) (O : J → Set E4) (P : E4 → AmbientMatrix I) (F : J → E4 → FrameColumn I)
    (h : J → J → E4 → SU2) (indexAt : Ω → J) (a : ChartForms Ω J) :
    let U := fun i => Subtype.val ⁻¹' O i
    (∀ i, IsOpen (O i)) → (∀ x : Ω, (x : E4) ∈ O (indexAt x)) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (P x) (F i x)) → ActualCocycle O h →
    (∀ i j x, x ∈ O i → x ∈ O j → (h i j x : Matrix2) = (F i x)ᴴ * F j x) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
    SmoothRows U a → GaugeEquation U (fun i j x => (h i j x : Matrix2)) a →
    nativeRealizedConnection Ω O P F h indexAt a := by
  intro U hOpen hIndex hFrame hCocycle hValue hSmooth ha hEq
  let g : J → J → Ω → Matrix2 := fun i j x => h i j x
  obtain ⟨hU, hCover, hId, hMul, hEntry, hSU⟩ :=
    the_actual_chosen_projection_cocycle_supplies_its_smooth_atlas Ω J O h indexAt
      hOpen hIndex hCocycle hSmooth
  obtain ⟨ZR, ZC, hBaseR, hBaseC, hIndexR, hIndexC, hCoordC, hCoordR, hCore, sm,
    Δ, hΔ, hΔNe, _hΔNorm, hΔPres, N, hFiber, hTopology, hBundle, hReal, hComplex,
    hNorm, hHermitian, _hRealNorm, hDet, A, hASmooth, hLeibniz, AZ, hA, hAZSmooth, hChart⟩ :=
    same_fundamental_cocycle_builds_native_SU2_connection Ω J U indexAt g a
      hU hCover hId hMul hEntry hSU ha hEq
  have hC (i j : J) (x : Ω) (z : SU2Model) :
      ZC.coordChange i j x z = Matrix.toEuclideanLin (h j i x : Matrix2) z :=
    congrArg (fun L : SU2Model →L[ℂ] SU2Model => L z) (hCoordC i j x)
  have hR (i j : J) (x : Ω) (z : SU2Model) :
      ZR.coordChange i j x z = Matrix.toEuclideanLin (h j i x : Matrix2) z := by
    rw [hCoordR]
    exact hC i j x z
  have hNative : NativeRealizationOfProjectionFrames Ω O P F h indexAt N := by
    refine ⟨ZR, ZC, hBaseR, hBaseC.trans hBaseR.symm, hIndexR, hIndexC, hC, hCoordR, hCore, sm,
      hFiber, hTopology, hBundle, hReal, hComplex, hNorm, hHermitian, ?_, Δ, hΔ, hΔNe, hDet, ?_⟩
    · intro x
      have hx := hIndex x
      have hAt := hFrame (indexAt x) x hx
      obtain ⟨L, hL⟩ :=
        the_actual_frame_embedding_is_its_original_hermitian_isometry I (P x) (F (indexAt x) x) hAt
      have hRange : Set.range L = {z | ambientRead (P x) z = z} := by
        rw [show (L : SU2Model → AmbientFiber I) = frameEmbed (F (indexAt x) x) from funext hL]
        exact (the_actual_frame_reads_its_own_projection_image_with_both_inverses
          I (P x) (F (indexAt x) x) hAt).2.2
      refine ⟨L, hRange, hL, ?_⟩
      intro i hi z
      rw [hL, hC]
      exact (the_actual_frame_switch_has_its_exact_original_coordinate_orientation
        I (P x) (F i x) (F (indexAt x) x) (h (indexAt x) i x)
        (hFrame i x hi) hAt (hValue (indexAt x) i x hx hi)).2 z
    · intro i j x hi hj z w
      exact (hΔPres i j x hi hj z w).2
  exact ⟨N, hNative, ZR, sm, hFiber, hTopology, hBundle, hReal, hBaseR, hIndexR, hR,
    A, AZ, hA, hASmooth, hAZSmooth, hLeibniz, hChart⟩


/-! Smooth matrix entries give smooth sections of the real cotangent hom bundle. -/

private theorem open_chart_apply {Ω : Opens E4} (x y : Ω) :
    extChartAt (𝓡 4) x y = (y : E4) := rfl

private theorem open_chart_source {Ω : Opens E4} (x y : Ω) :
    y ∈ (extChartAt (𝓡 4) x).source := by
  rw [extChartAt_source]
  exact ⟨Set.mem_univ y, by trivial⟩

private theorem open_tangent_change {Ω : Opens E4} (x₀ x y : Ω) :
    (tangentBundleCore (𝓡 4) Ω).coordChange (achart E4 x₀) (achart E4 x) y =
      ContinuousLinearMap.id ℝ E4 := by
  rw [tangentBundleCore_coordChange_achart, open_chart_apply]
  have he : (extChartAt (𝓡 4) x ∘ (extChartAt (𝓡 4) x₀).symm) =ᶠ[𝓝 (y : E4)] id := by
    filter_upwards [Ω.isOpen.mem_nhds y.property] with z hz
    let w : Ω := ⟨z, hz⟩
    have hw := (extChartAt (𝓡 4) x₀).left_inv (open_chart_source x₀ w)
    rw [open_chart_apply] at hw
    change extChartAt (𝓡 4) x ((extChartAt (𝓡 4) x₀).symm z) = z
    rw [hw, open_chart_apply]
  have hRange : Set.range (𝓡 4 : E4 → E4) = Set.univ := Set.range_id
  rw [hRange, fderivWithin_univ, he.fderiv_eq, fderiv_id]

private theorem open_derivative_smooth {Ω : Opens E4} {U : Set Ω} {f : Ω → ℂ}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f U) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] ℂ) ∞
      (fun x => @id (E4 →L[ℝ] ℂ) (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f x)) U := by
  intro x hx
  have hd := (hf.contMDiffAt (hU.mem_nhds hx)).mfderiv_const (m := ∞) (by simp)
  have hEq : inTangentCoordinates (𝓡 4) 𝓘(ℝ, ℂ) id f (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f) x =
      (fun y => @id (E4 →L[ℝ] ℂ) (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) f y)) := by
    funext y
    rw [inTangentCoordinates_eq _ _ _
      (by
        change y ∈ (chartAt E4 x).source
        have hs := open_chart_source x y
        rw [extChartAt_source] at hs
        exact hs) (by simp)]
    rw [show id x = x from rfl, show id y = y from rfl,
      tangentBundleCore_coordChange_model_space, open_tangent_change, ContinuousLinearMap.id_comp]
    ext w
    rfl
  rw [hEq] at hd
  exact hd.contMDiffWithinAt

private theorem row_coordinate {Ω : Opens E4} (x₀ x : Ω)
    (L : TangentSpace (𝓡 4) x →L[ℝ] ℂ) :
    ContinuousLinearMap.inCoordinates E4 (TangentSpace (𝓡 4))
      ℂ (fun _ : Ω => ℂ) x₀ x x₀ x L = @id (E4 →L[ℝ] ℂ) L := by
  unfold ContinuousLinearMap.inCoordinates
  have hx : x ∈ (tangentBundleCore (𝓡 4) Ω).baseSet (achart E4 x₀) := by
    change x ∈ (chartAt E4 x₀).source
    simpa only [extChartAt_source] using open_chart_source x₀ x
  change (Bundle.Trivial.trivialization Ω ℂ).continuousLinearMapAt ℝ x ∘SL
    (L ∘SL (trivializationAt E4 (tangentBundleCore (𝓡 4) Ω).Fiber x₀).symmL ℝ x) = L
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    (tangentBundleCore (𝓡 4) Ω).trivializationAt_symmL hx]
  change L ∘SL (tangentBundleCore (𝓡 4) Ω).coordChange (achart E4 x₀) (achart E4 x) x = L
  rw [open_tangent_change]
  ext w
  rfl

private theorem row_smooth_iff {Ω : Opens E4} {U : Set Ω}
    (f : (x : Ω) → TangentSpace (𝓡 4) x →L[ℝ] ℂ) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
      (fun x : Ω => (⟨x, f x⟩ :
        Bundle.TotalSpace (E4 →L[ℝ] ℂ) (fun y : Ω => TangentSpace (𝓡 4) y →L[ℝ] ℂ))) U ↔
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] ℂ) ∞ (fun x => @id (E4 →L[ℝ] ℂ) (f x)) U := by
  constructor
  · intro h x hx
    have hAt := (contMDiffWithinAt_hom_bundle _).mp (h x hx)
    simpa only [row_coordinate] using hAt.2
  · intro h x hx
    apply (contMDiffWithinAt_hom_bundle _).mpr
    exact ⟨contMDiffWithinAt_id, by simpa only [row_coordinate] using h x hx⟩

private theorem smooth_complex_smul {Ω : Opens E4} {U : Set Ω}
    {f : Ω → ℂ} {a : Ω → E4 →L[ℝ] ℂ}
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ f U)
    (ha : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] ℂ) ∞ a U) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] ℂ) ∞ (fun x => f x • a x) U := by
  have h : ContDiff ℝ ∞ (fun p : ℂ × (E4 →L[ℝ] ℂ) => p.1 • p.2) :=
    (contDiff_smul (𝕜 := ℂ) (F := E4 →L[ℝ] ℂ)).restrict_scalars ℝ
  have h' : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E4 →L[ℝ] ℂ))
      𝓘(ℝ, E4 →L[ℝ] ℂ) ∞ (fun p : ℂ × (E4 →L[ℝ] ℂ) => p.1 • p.2) := by
    have hi : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E4 →L[ℝ] ℂ))
        𝓘(ℝ, ℂ × (E4 →L[ℝ] ℂ)) ∞ (@id (ℂ × (E4 →L[ℝ] ℂ))) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact h.contMDiff.comp hi
  exact h'.comp_contMDiffOn (hf.prodMk ha)

theorem the_actual_smooth_unitary_gauge_reads_keep_tangent_linearity
    (Ω : Opens E4) (J : Type v) (U : J → Set Ω) (k : J → Ω → SU2) (a : ChartForms Ω J) :
    (∀ i, IsOpen (U i)) → SmoothGaugeOn U k → SmoothRows U a →
    ∃ b : ChartForms Ω J, SmoothRows U b ∧
      ∀ i x, x ∈ U i → ∀ w : TangentSpace (𝓡 4) x,
        chartForm b i x w = gaugeTransportRow (k i) x w (chartForm a i x w) := by
  intro hU hk ha
  let A (i : J) (p q : Fin 2) (x : Ω) : E4 →L[ℝ] ℂ :=
    (k i x : Matrix2) p 0 • @id (E4 →L[ℝ] ℂ) (a i 0 q x) +
      (k i x : Matrix2) p 1 • @id (E4 →L[ℝ] ℂ) (a i 1 q x) -
      @id (E4 →L[ℝ] ℂ) (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (k i y : Matrix2) p q) x)
  let b : ChartForms Ω J := fun i p q x =>
    (↑((k i x)⁻¹ : SU2) : Matrix2) 0 q • A i p 0 x +
      (↑((k i x)⁻¹ : SU2) : Matrix2) 1 q • A i p 1 x
  have hA (i : J) (p q : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] ℂ) ∞ (A i p q) (U i) :=
    ((smooth_complex_smul (hk i p 0) ((row_smooth_iff _).mp (ha i 0 q))).add
      (smooth_complex_smul (hk i p 1) ((row_smooth_iff _).mp (ha i 1 q)))).sub
      (open_derivative_smooth (hU i) (hk i p q))
  refine ⟨b, ?_, ?_⟩
  · intro i p q
    exact (row_smooth_iff _).mpr
      ((smooth_complex_smul (smooth_inverse_entries (hk i) 0 q) (hA i p 0)).add
        (smooth_complex_smul (smooth_inverse_entries (hk i) 1 q) (hA i p 1)))
  · intro i x _ w
    ext p q
    let K : Matrix2 := k i x
    let L : Matrix2 := (↑((k i x)⁻¹ : SU2) : Matrix2)
    let D := matrixDerivative (fun y => (k i y : Matrix2)) x w
    let C := chartForm a i x w
    have hAValue (j : Fin 2) : A i p j x w = K p 0 * C 0 j + K p 1 * C 1 j - D p j := rfl
    change L 0 q * A i p 0 x w + L 1 q * A i p 1 x w = ((K * C - D) * L) p q
    rw [hAValue, hAValue]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
    ring


private theorem derivative_inverse_adjoint {Ω : Opens E4} {k : Ω → SU2} {x : Ω}
    (hk : ∀ p q : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (k y : Matrix2) p q) x)
    (w : TangentSpace (𝓡 4) x) :
    matrixDerivative (fun y => (↑((k y)⁻¹ : SU2) : Matrix2)) x w =
      (matrixDerivative (fun y => (k y : Matrix2)) x w)ᴴ := by
  ext p q
  let L := Complex.conjCLE.toContinuousLinearMap
  have hVal (y : Ω) : (↑((k y)⁻¹ : SU2) : Matrix2) p q = L ((k y : Matrix2) q p) := by
    rw [su2_inverse_eq_adjoint]
    rfl
  have hFun : (fun y => (↑((k y)⁻¹ : SU2) : Matrix2) p q) =
      L ∘ (fun y => (k y : Matrix2) q p) := funext hVal
  have hd := (L.hasFDerivAt.hasMFDerivAt.comp x (hk q p).hasMFDerivAt).mfderiv
  change mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (↑((k y)⁻¹ : SU2) : Matrix2) p q) x w =
    L (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (k y : Matrix2) q p) x w)
  rw [hFun, hd]
  rfl

private theorem su2_adjugate (k : SU2) : (↑(k⁻¹) : Matrix2) = (k : Matrix2).adjugate := by
  have h : (k : Matrix2) * (k : Matrix2).adjugate = 1 := by
    have hd : (k : Matrix2).det = 1 := k.property.2
    rw [Matrix.mul_adjugate, hd, one_smul]
  calc
    (↑(k⁻¹) : Matrix2) = (↑(k⁻¹) : Matrix2) * ((k : Matrix2) * (k : Matrix2).adjugate) := by
      rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, su2_inverse_mul, one_mul]

private theorem logarithmic_derivative_trace {Ω : Opens E4} {k : Ω → SU2} {x : Ω}
    (hk : ∀ p q : Fin 2, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (k y : Matrix2) p q) x)
    (w : TangentSpace (𝓡 4) x) :
    Matrix.trace (matrixDerivative (fun y => (k y : Matrix2)) x w *
      (↑((k x)⁻¹ : SU2) : Matrix2)) = 0 := by
  let K : Matrix2 := k x
  let D := matrixDerivative (fun y => (k y : Matrix2)) x w
  have hd := ((hk 0 0).hasMFDerivAt.mul (hk 1 1).hasMFDerivAt).sub
    ((hk 0 1).hasMFDerivAt.mul (hk 1 0).hasMFDerivAt)
  have hDet :
      ((fun y => (k y : Matrix2) 0 0) * (fun y => (k y : Matrix2) 1 1)) -
          ((fun y => (k y : Matrix2) 0 1) * (fun y => (k y : Matrix2) 1 0)) =
        (fun _ : Ω => (1 : ℂ)) := by
    funext y
    exact (Matrix.det_fin_two (k y : Matrix2)).symm.trans (k y).property.2
  have hZero := hd.mfderiv
  rw [hDet, mfderiv_const] at hZero
  have hv := congrArg (fun L : E4 →L[ℝ] ℂ => L w) hZero
  change 0 = (K 0 0 * D 1 1 + K 1 1 * D 0 0) -
    (K 0 1 * D 1 0 + K 1 0 * D 0 1) at hv
  rw [su2_adjugate]
  change Matrix.trace (D * K.adjugate) = 0
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -hv

theorem the_actual_smooth_gauge_carries_skew_hermitian_trace_zero
    (Ω : Opens E4) (J : Type v) (U : J → Set Ω) (k : J → Ω → SU2) (a : ChartForms Ω J) :
    (∀ i, IsOpen (U i)) → SmoothGaugeOn U k →
    ∀ i x, x ∈ U i → ∀ w : TangentSpace (𝓡 4) x,
      let A := chartForm a i x w
      let B := gaugeTransportRow (k i) x w A
      Aᴴ = -A → Matrix.trace A = 0 → Bᴴ = -B ∧ Matrix.trace B = 0 := by
  intro hU hk i x hx w A B hA hTrace
  let K : Matrix2 := k i x
  let L : Matrix2 := (↑((k i x)⁻¹ : SU2) : Matrix2)
  let D := matrixDerivative (fun y => (k i y : Matrix2)) x w
  have hL : Kᴴ = L := (su2_inverse_eq_adjoint (k i x)).symm
  have hK : Lᴴ = K := by rw [← hL, Matrix.conjTranspose_conjTranspose]
  have hLK : L * K = 1 := su2_inverse_mul (k i x)
  have hd := differentiable_entries (hU i) hx (hk i)
  have hD : Dᴴ = -(L * D * L) :=
    (derivative_inverse_adjoint hd w).symm.trans
      (the_actual_smooth_unitary_gauge_has_its_inverse_derivative Ω (U i) (k i)
        (hU i) (hk i) x hx w)
  have hDT : Matrix.trace (D * L) = 0 := logarithmic_derivative_trace hd w
  change ((K * A - D) * L)ᴴ = -((K * A - D) * L) ∧ Matrix.trace ((K * A - D) * L) = 0
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      hK, hA, hL, hD]
    calc
      _ = -(K * A * L) + (K * L) * D * L := by noncomm_ring
      _ = _ := by rw [show K * L = 1 from su2_mul_inverse (k i x), one_mul]; noncomm_ring
  · rw [sub_mul, Matrix.trace_sub, hDT, sub_zero, Matrix.trace_mul_comm (K * A) L,
      ← mul_assoc, hLK, one_mul, hTrace]


private theorem smooth_matrix_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {S : Set E4} {A : E4 → Matrix m n ℂ} (hA : ContDiffOn ℝ ∞ A S) (i : m) (j : n) :
    ContDiffOn ℝ ∞ (fun x => A x i j) S := by
  let L : Matrix m n ℂ →ₗ[ℝ] ℂ := ⟨⟨fun B => B i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hA

private theorem smooth_matrix_of_entries {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {S : Set E4} {A : E4 → Matrix m n ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) S) : ContDiffOn ℝ ∞ A S := by
  let L : (m → n → ℂ) →ₗ[ℝ] Matrix m n ℂ :=
    ⟨⟨Matrix.of, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (hA i)))

private theorem smooth_matrix_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] {S : Set E4} {A : E4 → Matrix m n ℂ}
    {B : E4 → Matrix n l ℂ} (hA : ContDiffOn ℝ ∞ A S) (hB : ContDiffOn ℝ ∞ B S) :
    ContDiffOn ℝ ∞ (fun x => A x * B x) S := by
  apply smooth_matrix_of_entries
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum (fun k _ => (smooth_matrix_entry hA i k).mul (smooth_matrix_entry hB k j))

private theorem smooth_matrix_adjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Set E4} {A : E4 → Matrix m n ℂ}
    (hA : ContDiffOn ℝ ∞ A S) : ContDiffOn ℝ ∞ (fun x => (A x)ᴴ) S := by
  apply smooth_matrix_of_entries
  intro i j
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (smooth_matrix_entry hA j i)

private theorem smooth_frame_reads {I : Type u} {J : Type v} [Fintype I] [DecidableEq I]
    {O : J → Set E4} {F : J → E4 → FrameColumn I} {h : J → J → E4 → SU2}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (O i))
    (hValue : ∀ i j x, x ∈ O i → x ∈ O j → (h i j x : Matrix2) = (F i x)ᴴ * F j x) :
    ∀ i j, ContDiffOn ℝ ∞ (fun x => (h i j x : Matrix2)) (O i ∩ O j) := by
  intro i j
  exact (smooth_matrix_mul (smooth_matrix_adjoint ((hF i).mono inter_subset_left))
    ((hF j).mono inter_subset_right)).congr (fun x hx => hValue i j x hx.1 hx.2)

theorem the_actual_smooth_polar_gauge_carries_the_same_chart_connection_into_native_realization :

  ∀ (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (Ω : Opens E4) (O : J → Set E4) (P Q V : E4 → AmbientMatrix I)
    (F G : J → E4 → FrameColumn I) (h h' : J → J → E4 → SU2)
    (indexAt : Ω → J) (a : ChartForms Ω J),
    let U := fun i => Subtype.val ⁻¹' O i
    (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (F i) (O i) ∧ ContDiffOn ℝ ∞ (G i) (O i) ∧
      ContDiffOn ℝ ∞ V (O i)) → (∀ x : Ω, (x : E4) ∈ O (indexAt x)) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (P x) (F i x) ∧ NativeProjectionFrame (Q x) (G i x)) →
    (∀ i x, x ∈ O i → (V x)ᴴ * V x = P x ∧ V x * (V x)ᴴ = Q x ∧
      Q x * V x = V x ∧ V x * P x = V x ∧ quaternionicConj (V x) = V x) →
    ActualCocycle O h → ActualCocycle O h' →
    (∀ i j x, x ∈ O i → x ∈ O j →
      (h i j x : Matrix2) = (F i x)ᴴ * F j x ∧ (h' i j x : Matrix2) = (G i x)ᴴ * G j x) →
    SmoothRows U a → GaugeEquation U (fun i j x => (h i j x : Matrix2)) a →
    ∃ (k : J → E4 → SU2) (b : ChartForms Ω J),
      (∀ i x, x ∈ O i → (k i x : Matrix2) = (G i x)ᴴ * (V x * F i x)) ∧
      (∀ i j x, x ∈ O i → x ∈ O j → h' i j x = k i x * h i j x * (k j x)⁻¹) ∧
      (∀ i x, x ∈ U i → ∀ w : TangentSpace (𝓡 4) x,
        chartForm b i x w = gaugeTransportRow (fun y : Ω => k i y) x w (chartForm a i x w)) ∧
      nativeRealizedConnection Ω O Q G h' indexAt b := by
  intro I J _ _ Ω O P Q V F G h h' indexAt a U hs hIndex hFrame hV hC hC' hValue ha haEq
  obtain ⟨k, hRead, hTransport⟩ := the_actual_polar_frames_read_the_same_fundamental_gauge
    I J O P Q V F G h h' hFrame hV hValue
  have hOpen (i : J) := (hs i).1
  have hOpenU (i : J) : IsOpen (U i) := (hOpen i).preimage continuous_subtype_val
  have hF (i : J) := (hs i).2.1
  have hG (i : J) := (hs i).2.2.1
  have hSmoothK (i : J) : ContDiffOn ℝ ∞ (fun x => (k i x : Matrix2)) (O i) :=
    (smooth_matrix_mul (smooth_matrix_adjoint (hG i))
      (smooth_matrix_mul (hs i).2.2.2 (hF i))).congr (fun x hx => (hRead i x hx).1)
  have hK : SmoothGaugeOn U (fun i (x : Ω) => k i x) := fun i =>
    the_actual_open_restriction_of_smooth_overlap_has_its_manifold_entries
      Ω (O i) (fun x => (k i x : Matrix2)) (hSmoothK i)
  have hSmooth := smooth_frame_reads hF (fun i j x hi hj => (hValue i j x hi hj).1)
  have hSmooth' := smooth_frame_reads hG (fun i j x hi hj => (hValue i j x hi hj).2)
  have hEntries (i j : J) (p q : Fin 2) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x : Ω => (h i j x : Matrix2) p q) (U i ∩ U j) := by
    simpa only [U, Set.preimage_inter] using
      the_actual_open_restriction_of_smooth_overlap_has_its_manifold_entries
        Ω (O i ∩ O j) (fun x => (h i j x : Matrix2)) (hSmooth i j) p q
  obtain ⟨b, hb, hbValue⟩ :=
    the_actual_smooth_unitary_gauge_reads_keep_tangent_linearity Ω J U (fun i x => k i x) a
      hOpenU hK ha
  have hTrans (i j : J) (x : Ω) (hi : x ∈ U i) (hj : x ∈ U j) :
      (h' i j x : Matrix2) =
        gaugeTransportTransition (fun i (y : Ω) => k i y) (fun i j y => (h i j y : Matrix2)) i j x :=
    congrArg (fun g : SU2 => (g : Matrix2)) (hTransport i j x hi hj)
  have hbEq := the_actual_smooth_gauge_connection_keeps_its_overlap_equation
    Ω J U (fun i x => k i x) (fun i j x => (h i j x : Matrix2))
      (fun i j x => (h' i j x : Matrix2)) a b hOpenU hK hEntries haEq hTrans hbValue
  exact ⟨k, b, fun i x hx => (hRead i x hx).1, hTransport, hbValue,
    the_actual_smooth_projection_frames_keep_their_same_native_connection
      I J Ω O Q G h' indexAt b hOpen hIndex (fun i x hx => (hFrame i x hx).2) hC'
        (fun i j x hi hj => (hValue i j x hi hj).2) hSmooth' hb hbEq⟩

end KnotHolonomy.ProofExecution20261113.OriginalProjectionFramesCarryTheirActualNativeConnection

