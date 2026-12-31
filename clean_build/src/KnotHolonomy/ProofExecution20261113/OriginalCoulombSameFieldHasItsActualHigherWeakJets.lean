import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracGraphApproximation
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

abbrev E4 := S4StereographicMetric.E4
abbrev R4 := EuclideanSpace ℝ (Fin 2 × Fin 2)
abbrev C4 := EuclideanSpace ℂ (Fin 2 × Fin 2)

def realToComplex (x : R4) : C4 :=
  WithLp.toLp 2 (fun i => (x i : ℂ))

def complexRealPart (x : C4) : R4 :=
  WithLp.toLp 2 (fun i => (x i).re)

def complexImagPart (x : C4) : R4 :=
  WithLp.toLp 2 (fun i => (x i).im)

def firstWeakJet {𝕜 : Type} [RCLike 𝕜]
    (v j : E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2)) (i : Fin 4) : Prop :=
  ∀ φ : E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2),
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : E4, inner 𝕜 (φ x) (j x)) =
        -(∫ x : E4, inner 𝕜 (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x))

def weakFirstOrder {𝕜 : Type} [RCLike 𝕜]
    (A : Fin 4 → E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2 × Fin 2))
    (B : E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2 × Fin 2))
    (v g : E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2)) : Prop :=
  ∀ φ : E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2),
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let a := fun x : E4 =>
      -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
        (S4StereographicMetric.basis i)) + (B x).adjoint (φ x)
    Integrable (fun x => inner 𝕜 (φ x) (g x)) ∧
    Integrable (fun x => inner 𝕜 (a x) (v x)) ∧
    (∫ x, inner 𝕜 (φ x) (g x)) = ∫ x, inner 𝕜 (a x) (v x)

def actualFirstOrder {𝕜 : Type} [RCLike 𝕜]
    (A : Fin 4 → E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2 × Fin 2))
    (B : E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2 × Fin 2))
    (f : E4 → EuclideanSpace 𝕜 (Fin 2 × Fin 2)) (x : E4) :=
  (∑ i : Fin 4, A i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + B x (f x)

open scoped InnerProductSpace NNReal
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private abbrev Fiber (𝕜 : Type) := EuclideanSpace 𝕜 (Fin 2 × Fin 2)
private abbrev Coeff (𝕜 : Type) [RCLike 𝕜] := Fiber 𝕜 →L[𝕜] Fiber 𝕜
private abbrev L2C := Lp C4 2 (volume : Measure E4)
private abbrev dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E4 → E) (i : Fin 4) (x : E4) := fderiv ℝ f x (S4StereographicMetric.basis i)

private def testAdj {𝕜 : Type} [RCLike 𝕜]
    (A : Fin 4 → E4 → Coeff 𝕜) (B : E4 → Coeff 𝕜) (φ : E4 → Fiber 𝕜) (x : E4) :=
  -(∑ i, dx (fun y => (A i y).adjoint (φ y)) i x) + (B x).adjoint (φ x)

private theorem dx_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (dx f i) :=
  (ContinuousLinearMap.apply ℝ E (S4StereographicMetric.basis i)).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem compact_of_support_subset {E F : Type} [Zero E] [Zero F]
    {f : E4 → E} {g : E4 → F} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ Function.support g) : HasCompactSupport f :=
  hg.mono h

private theorem compact_comp_clm {𝕜 E F : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L : E →L[𝕜] F) {f : E4 → E} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => L (f x)) :=
  compact_of_support_subset hf (fun x hx h0 => hx (by simp [h0]))

private theorem integral_pair_lp {𝕜 : Type} [RCLike 𝕜]
    {f g : E4 → Fiber 𝕜} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, inner 𝕜 (f x) (g x)) = inner 𝕜 (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem integrable_pair {𝕜 : Type} [RCLike 𝕜]
    {f g : E4 → Fiber 𝕜} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner 𝕜 (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := 𝕜) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem clm_dx {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : E4) :
    dx (fun y => L (f y)) i x = L (dx f i x) := by
  change fderiv ℝ (L ∘ f) x (S4StereographicMetric.basis i) = _
  rw [(L.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

private theorem firstWeakJet_congr {𝕜 : Type} [RCLike 𝕜] {v v' j j' : E4 → Fiber 𝕜}
    {i : Fin 4} (h : firstWeakJet v j i) (hv : v =ᵐ[volume] v')
    (hj : j =ᵐ[volume] j') : firstWeakJet v' j' i := by
  intro φ hφ hc
  rw [← integral_congr_ae (hj.mono (fun x hx => congrArg (inner 𝕜 (φ x)) hx)),
      ← integral_congr_ae (hv.mono (fun x hx => congrArg (inner 𝕜 (dx φ i x)) hx))]
  exact h φ hφ hc

/-! Compact buffering preserves the weak test on the support of the unknown. -/

private theorem weak_buffer
    {A Ac : Fin 4 → E4 → Coeff ℂ} {B Bc : E4 → Coeff ℂ}
    {U K : Set E4} (hU : IsOpen U) (hKU : K ⊆ U)
    (hA : ∀ i, EqOn (A i) (Ac i) U) (hB : EqOn B Bc U)
    {v g : E4 → C4} (hv : Function.support v ⊆ K)
    (hw : weakFirstOrder A B v g) : weakFirstOrder Ac Bc v g := by
  intro φ hφ hc
  have hTest :
      (fun x => inner ℂ (testAdj Ac Bc φ x) (v x)) =
      (fun x => inner ℂ (testAdj A B φ x) (v x)) := by
    funext x
    by_cases hx : x ∈ Function.support v
    · have hxU := hKU (hv hx)
      have hd (i : Fin 4) : dx (fun y => (A i y).adjoint (φ y)) i x =
          dx (fun y => (Ac i y).adjoint (φ y)) i x := by
        have heq : (fun y => (A i y).adjoint (φ y)) =ᶠ[𝓝 x]
            (fun y => (Ac i y).adjoint (φ y)) :=
          (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hxU).mono (fun y hy => congrArg (fun L : Coeff ℂ => L.adjoint (φ y)) (hA i hy))
        exact congrArg (fun L : E4 →L[ℝ] C4 => L (S4StereographicMetric.basis i)) heq.fderiv_eq
      simp only [testAdj, ← hd, hB hxU]
    · have hx0 : v x = 0 := by classical exact not_not.mp hx
      simp only [hx0, inner_zero_right]
  have h := hw φ hφ hc
  change Integrable (fun x => inner ℂ (φ x) (g x)) ∧
    Integrable (fun x => inner ℂ (testAdj A B φ x) (v x)) ∧
    (∫ x, inner ℂ (φ x) (g x)) = ∫ x, inner ℂ (testAdj A B φ x) (v x) at h
  change Integrable (fun x => inner ℂ (φ x) (g x)) ∧
    Integrable (fun x => inner ℂ (testAdj Ac Bc φ x) (v x)) ∧
    (∫ x, inner ℂ (φ x) (g x)) = ∫ x, inner ℂ (testAdj Ac Bc φ x) (v x)
  rwa [hTest]

theorem the_same_principal_row_has_its_actual_compact_buffer :
    ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (B : E4 → C4 →L[ℂ] C4)
      (χ : E4 → ℝ) (U K : Set E4),
      (∀ i, ContDiff ℝ ∞ (A i)) → ContDiff ℝ ∞ B →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → IsOpen U → K ⊆ U → EqOn χ 1 U →
      let Ac : Fin 4 → E4 → C4 →L[ℂ] C4 := fun i x => χ x • A i x
      let Bc : E4 → C4 →L[ℂ] C4 := fun x => χ x • B x
      (∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i)) ∧
      ContDiff ℝ ∞ Bc ∧ HasCompactSupport Bc ∧
      (∀ (v g : E4 → C4), Function.support v ⊆ K →
        (weakFirstOrder A B v g ↔ weakFirstOrder Ac Bc v g)) ∧
      ∀ f : E4 → C4, EqOn (actualFirstOrder A B f) (actualFirstOrder Ac Bc f) U := by
  intro A B χ U K hA hB hχ hc hU hKU hOne Ac Bc
  have hAc (i : Fin 4) : EqOn (A i) (Ac i) U := by
    intro x hx
    change A i x = χ x • A i x
    rw [show χ x = 1 from hOne hx, one_smul]
  have hBc : EqOn B Bc U := by
    intro x hx
    change B x = χ x • B x
    rw [show χ x = 1 from hOne hx, one_smul]
  have hcap (M : E4 → Coeff ℂ) (hM : ContDiff ℝ ∞ M) :
      ContDiff ℝ ∞ (fun x => χ x • M x) ∧ HasCompactSupport (fun x => χ x • M x) := by
    refine ⟨hχ.smul hM, ?_⟩
    exact compact_of_support_subset hc (fun x hx hz => hx (by change χ x • M x = 0; rw [hz]; exact zero_smul ℝ (M x)))
  refine ⟨fun i => hcap (A i) (hA i), (hcap B hB).1, (hcap B hB).2, ?_, ?_⟩
  · intro v g hv
    exact ⟨weak_buffer hU hKU hAc hBc hv,
      weak_buffer hU hKU (fun i => (hAc i).symm) hBc.symm hv⟩
  · intro f x hx
    simp only [actualFirstOrder, hAc _ hx, hBc hx]

private def adjointRealL (𝕜 : Type) [RCLike 𝕜] : Coeff 𝕜 →L[ℝ] Coeff 𝕜 :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := by
        intro a L
        change ContinuousLinearMap.adjoint (a • L) = a • ContinuousLinearMap.adjoint L
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) a L,
          RCLike.real_smul_eq_coe_smul (K := 𝕜) a (ContinuousLinearMap.adjoint L)]
        exact (map_smulₛₗ ContinuousLinearMap.adjoint (a : 𝕜) L).trans (by rw [RCLike.conj_ofReal]) }
    1 (fun L => by simp)

private theorem adjoint_apply_smooth {𝕜 : Type} [RCLike 𝕜]
    {A : E4 → Coeff 𝕜} {φ : E4 → Fiber 𝕜}
    (hA : ContDiff ℝ ∞ A) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => (A x).adjoint (φ x)) := by
  let restr := ContinuousLinearMap.restrictScalarsL 𝕜 (Fiber 𝕜) (Fiber 𝕜) ℝ ℝ
  exact (restr.contDiff.comp ((adjointRealL 𝕜).contDiff.comp hA)).clm_apply hφ

private theorem adjoint_apply_compact {𝕜 : Type} [RCLike 𝕜]
    (A : E4 → Coeff 𝕜) {φ : E4 → Fiber 𝕜} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x => (A x).adjoint (φ x)) :=
  compact_of_support_subset hφ (fun x hx h0 => hx (by simp [h0]))

private theorem testAdj_smooth {𝕜 : Type} [RCLike 𝕜]
    {A : Fin 4 → E4 → Coeff 𝕜} {B : E4 → Coeff 𝕜} {φ : E4 → Fiber 𝕜}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (testAdj A B φ) :=
  ((ContDiff.sum fun i _ => dx_smooth (adjoint_apply_smooth (hA i) hφ) i).neg).add
    (adjoint_apply_smooth hB hφ)

private theorem testAdj_compact {𝕜 : Type} [RCLike 𝕜]
    (A : Fin 4 → E4 → Coeff 𝕜) (B : E4 → Coeff 𝕜) {φ : E4 → Fiber 𝕜} (hφ : HasCompactSupport φ) :
    HasCompactSupport (testAdj A B φ) := by
  refine hφ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport φ))
  intro x hx
  by_contra hn
  have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hn
  have hD (i : Fin 4) : dx (fun y => (A i y).adjoint (φ y)) i x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hsub : tsupport (fun y => (A i y).adjoint (φ y)) ⊆ tsupport φ :=
      closure_mono (fun z hz hz0 => hz (by simp [hz0]))
    exact hn (hsub (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i) hmem))
  apply hx
  simp only [testAdj, hD, h0, map_zero, Finset.sum_const_zero, neg_zero, add_zero]

/-! Complexify the same four real components and split the adjoint test by real and imaginary parts. -/

private abbrev Color := Fin 2 × Fin 2

private def reL : C4 →L[ℝ] R4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Color => ℝ)).symm.toContinuousLinearMap.comp
    (.pi fun c => Complex.reCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Color => ℂ) c))

private def imL : C4 →L[ℝ] R4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Color => ℝ)).symm.toContinuousLinearMap.comp
    (.pi fun c => Complex.imCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Color => ℂ) c))

private def liftL : R4 →L[ℝ] C4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Color => ℂ)).symm.toContinuousLinearMap.comp
    (.pi fun c => Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Color => ℝ) c))

@[simp] private theorem reL_def (z : C4) : reL z = complexRealPart z := rfl
@[simp] private theorem imL_def (z : C4) : imL z = complexImagPart z := rfl
@[simp] private theorem liftL_def (x : R4) : liftL x = realToComplex x := rfl

private theorem realPart_lift (x : R4) : reL (realToComplex x) = x := by
  apply PiLp.ext
  intro c
  rfl

private theorem realPart_smul (a : ℂ) (z : C4) :
    reL (a • z) = a.re • reL z - a.im • imL z := by
  apply PiLp.ext
  intro c
  change (a * z c).re = a.re * (z c).re - a.im * (z c).im
  exact Complex.mul_re _ _

private theorem imagPart_smul (a : ℂ) (z : C4) :
    imL (a • z) = a.re • imL z + a.im • reL z := by
  apply PiLp.ext
  intro c
  change (a * z c).im = a.re * (z c).im + a.im * (z c).re
  exact Complex.mul_im _ _

private def complexExtension (L : Coeff ℝ) : Coeff ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => liftL (L (reL z)) + Complex.I • liftL (L (imL z))
      map_add' := by
        intro x y
        simp only [map_add, smul_add]
        abel
      map_smul' := by
        intro a z
        rw [realPart_smul, imagPart_smul]
        have hl (u v : R4) :
            (liftL (a.re • u - a.im • v) + Complex.I • liftL (a.re • v + a.im • u)) =
              a • (liftL u + Complex.I • liftL v) := by
          apply PiLp.ext
          intro c
          change (↑(a.re * u c - a.im * v c) : ℂ) + Complex.I * ↑(a.re * v c + a.im * u c) =
            a * ((u c : ℂ) + Complex.I * (v c : ℂ))
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        simpa only [map_add, map_sub, map_smul, RingHom.id_apply] using hl (L (reL z)) (L (imL z)) }

private def extensionL : Coeff ℝ →L[ℝ] Coeff ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := complexExtension
      map_add' := by
        intro L M
        apply ContinuousLinearMap.ext
        intro z
        change liftL ((L + M) (reL z)) + Complex.I • liftL ((L + M) (imL z)) =
          (liftL (L (reL z)) + Complex.I • liftL (L (imL z))) +
            (liftL (M (reL z)) + Complex.I • liftL (M (imL z)))
        simp only [add_apply, map_add, smul_add]
        abel
      map_smul' := by
        intro a L
        apply ContinuousLinearMap.ext
        intro z
        change liftL ((a • L) (reL z)) + Complex.I • liftL ((a • L) (imL z)) =
          a • (liftL (L (reL z)) + Complex.I • liftL (L (imL z)))
        simp only [smul_apply, map_smul, smul_add]
        rw [smul_comm Complex.I a] }

private theorem extension_apply (L : Coeff ℝ) (z : C4) :
    extensionL L z = realToComplex (L (complexRealPart z)) +
      Complex.I • realToComplex (L (complexImagPart z)) := rfl

private theorem extension_on_real (L : Coeff ℝ) (x : R4) :
    extensionL L (realToComplex x) = realToComplex (L x) := by
  change liftL (L (reL (realToComplex x))) + Complex.I • liftL (L (imL (realToComplex x))) = _
  have hi : imL (realToComplex x) = 0 := by
    apply PiLp.ext
    intro c
    rfl
  rw [realPart_lift, hi]
  simp only [map_zero, smul_zero, add_zero, liftL_def]

private theorem pairing_re (z : C4) (u : R4) :
    (inner ℂ z (realToComplex u)).re = inner ℝ (reL z) u := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (inner ℂ (z c) (u c : ℂ)).re = inner ℝ (z c).re (u c)
  simp [RCLike.inner_apply, Complex.mul_re]

private theorem pairing_im (z : C4) (u : R4) :
    (inner ℂ z (realToComplex u)).im = -inner ℝ (imL z) u := by
  simp only [PiLp.inner_apply, Complex.im_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  change (inner ℂ (z c) (u c : ℂ)).im = -inner ℝ (z c).im (u c)
  simp [RCLike.inner_apply, Complex.mul_im]

private theorem adjoint_extension_re (L : Coeff ℝ) (z : C4) :
    reL ((extensionL L).adjoint z) = L.adjoint (reL z) := by
  apply ext_inner_right ℝ
  intro u
  rw [← pairing_re, ContinuousLinearMap.adjoint_inner_left, extension_on_real,
      pairing_re, ContinuousLinearMap.adjoint_inner_left]

private theorem adjoint_extension_im (L : Coeff ℝ) (z : C4) :
    imL ((extensionL L).adjoint z) = L.adjoint (imL z) := by
  apply ext_inner_right ℝ
  intro u
  apply neg_injective
  rw [← pairing_im, ContinuousLinearMap.adjoint_inner_left, extension_on_real,
      pairing_im, ContinuousLinearMap.adjoint_inner_left]

private theorem adjoint_extension_test (A : Fin 4 → E4 → Coeff ℝ) (B : E4 → Coeff ℝ)
    (φ : E4 → C4) (P : C4 →L[ℝ] R4)
    (hp : ∀ (L : Coeff ℝ) z, P ((extensionL L).adjoint z) = L.adjoint (P z))
    (hs : ∀ i, ContDiff ℝ ∞ (fun x => ((extensionL (A i x)).adjoint) (φ x))) (x : E4) :
    P (testAdj (fun i x => extensionL (A i x)) (fun x => extensionL (B x)) φ x) =
      testAdj A B (fun y => P (φ y)) x := by
  simp only [testAdj, map_add, map_neg, map_sum, hp]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← clm_dx P (hs i)]
  simp only [hp]

private theorem lift_integral_re {φ : E4 → C4} {u : E4 → R4}
    (h : Integrable (fun x => inner ℂ (φ x) (realToComplex (u x)))) :
    (∫ x, inner ℂ (φ x) (realToComplex (u x))).re = ∫ x, inner ℝ (reL (φ x)) (u x) := by
  simpa only [Complex.reCLM_apply, pairing_re] using (Complex.reCLM.integral_comp_comm h).symm

private theorem lift_integral_im {φ : E4 → C4} {u : E4 → R4}
    (h : Integrable (fun x => inner ℂ (φ x) (realToComplex (u x)))) :
    (∫ x, inner ℂ (φ x) (realToComplex (u x))).im = -(∫ x, inner ℝ (imL (φ x)) (u x)) := by
  simpa only [Complex.imCLM_apply, pairing_im, integral_neg] using
    (Complex.imCLM.integral_comp_comm h).symm
theorem the_actual_real_four_component_row_has_its_same_complex_weak_test :
    ∀ (A : Fin 4 → E4 → R4 →L[ℝ] R4) (B : E4 → R4 →L[ℝ] R4),
      (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
      ContDiff ℝ ∞ B → HasCompactSupport B →
      ∃ (Ac : Fin 4 → E4 → C4 →L[ℂ] C4) (Bc : E4 → C4 →L[ℂ] C4),
        (∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i)) ∧
        ContDiff ℝ ∞ Bc ∧ HasCompactSupport Bc ∧
        (∀ i x z, Ac i x z =
          realToComplex (A i x (complexRealPart z)) + Complex.I • realToComplex (A i x (complexImagPart z))) ∧
        (∀ x z, Bc x z =
          realToComplex (B x (complexRealPart z)) + Complex.I • realToComplex (B x (complexImagPart z))) ∧
        ∀ (v g : E4 → R4), MemLp v 2 volume → MemLp g 2 volume →
          (weakFirstOrder A B v g ↔
            weakFirstOrder Ac Bc (realToComplex ∘ v) (realToComplex ∘ g)) := by
  intro A B hA hB hBc
  let Ac (i : Fin 4) (x : E4) := extensionL (A i x)
  let Bc (x : E4) := extensionL (B x)
  have ha (i : Fin 4) : ContDiff ℝ ∞ (Ac i) := extensionL.contDiff.comp (hA i).1
  have hb : ContDiff ℝ ∞ Bc := extensionL.contDiff.comp hB
  refine ⟨Ac, Bc, fun i => ⟨ha i, compact_comp_clm extensionL (hA i).2⟩, hb,
    compact_comp_clm extensionL hBc, fun i x => extension_apply (A i x),
    fun x => extension_apply (B x), ?_⟩
  intro v g hv hg
  have hvc : MemLp (realToComplex ∘ v) 2 volume := hv.continuousLinearMap_comp liftL
  have hgc : MemLp (realToComplex ∘ g) 2 volume := hg.continuousLinearMap_comp liftL
  have hAdj (φ : E4 → C4) (hs : ContDiff ℝ ∞ φ) (P : C4 →L[ℝ] R4)
      (hp : ∀ (L : Coeff ℝ) z, P ((extensionL L).adjoint z) = L.adjoint (P z)) :
      (fun x => P (testAdj Ac Bc φ x)) = testAdj A B (fun x => P (φ x)) :=
    funext (adjoint_extension_test A B φ P hp fun i => adjoint_apply_smooth (ha i) hs)
  constructor
  · intro hw φ hφ hc
    let ψ := testAdj Ac Bc φ
    have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
    have hψLp : MemLp ψ 2 volume :=
      (testAdj_smooth ha hb hφ).continuous.memLp_of_hasCompactSupport (testAdj_compact Ac Bc hc)
    have h₁ := integrable_pair hφLp hgc
    have h₂ := integrable_pair hψLp hvc
    refine ⟨h₁, h₂, ?_⟩
    change (∫ x, inner ℂ (φ x) (realToComplex (g x))) =
      ∫ x, inner ℂ (ψ x) (realToComplex (v x))
    apply Complex.ext
    · rw [lift_integral_re h₁, lift_integral_re h₂]
      simp only [ψ, congrFun (hAdj φ hφ reL adjoint_extension_re)]
      exact (hw _ (reL.contDiff.comp hφ) (compact_comp_clm reL hc)).2.2
    · rw [lift_integral_im h₁, lift_integral_im h₂]
      simp only [ψ, congrFun (hAdj φ hφ imL adjoint_extension_im)]
      exact congrArg Neg.neg (hw _ (imL.contDiff.comp hφ) (compact_comp_clm imL hc)).2.2
  · intro hw φ hφ hc
    let ψ (x : E4) := liftL (φ x)
    have hψ : ContDiff ℝ ∞ ψ := liftL.contDiff.comp hφ
    have hre : (fun x => reL (ψ x)) = φ := funext (fun x => realPart_lift (φ x))
    obtain ⟨h₁, h₂, heq⟩ := hw ψ hψ (compact_comp_clm liftL hc)
    change (∫ x, inner ℂ (ψ x) (realToComplex (g x))) =
      (∫ x, inner ℂ (testAdj Ac Bc ψ x) (realToComplex (v x))) at heq
    have hInt₁ := integrable_pair (hφ.continuous.memLp_of_hasCompactSupport hc) hg
    have hInt₂ := integrable_pair
      ((testAdj_smooth (fun i => (hA i).1) hB hφ).continuous.memLp_of_hasCompactSupport
        (testAdj_compact A B hc)) hv
    refine ⟨hInt₁, hInt₂, ?_⟩
    change Integrable (fun x => inner ℂ (testAdj Ac Bc ψ x) (realToComplex (v x))) at h₂
    have hr := congrArg Complex.re heq
    rw [lift_integral_re h₁, lift_integral_re h₂] at hr
    change (∫ x, inner ℝ (φ x) (g x)) = ∫ x, inner ℝ (testAdj A B φ x) (v x)
    simpa only [congrFun hre, congrFun (hAdj ψ hψ reL adjoint_extension_re)] using hr

/-! Close the coordinate derivatives along the compact approximation supplied by B342. -/

private def innerRealBilinear : C4 →L[ℝ] C4 →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (inner ℂ)
      (fun _ _ _ => inner_add_left _ _ _)
      (fun _ _ _ => inner_smul_real_left _ _ _)
      (fun _ _ _ => inner_add_right _ _ _)
      (fun _ _ _ => inner_smul_real_right _ _ _))
    1 (fun u v => by
      change ‖inner ℂ u v‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using norm_inner_le_norm u v)

private theorem smooth_firstWeakJet {m : E4 → C4} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) (i : Fin 4) :
    firstWeakJet m (dx m i) i := by
  intro φ hφ hφc
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdp : MemLp (dx φ i) 2 volume :=
    (dx_smooth hφ i).continuous.memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  have hu : MemLp m 2 volume := hm.continuous.memLp_of_hasCompactSupport hc
  have hdu : MemLp (dx m i) 2 volume :=
    (dx_smooth hm i).continuous.memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerRealBilinear) (v := S4StereographicMetric.basis i)
    (integrable_pair hdp hu) (integrable_pair hp hdu) (integrable_pair hp hu)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hm.differentiable (by simp) x)

private theorem smooth_actual_sub (A : Fin 4 → E4 → Coeff ℂ) (B : E4 → Coeff ℂ)
    {u v : E4 → C4} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    actualFirstOrder A B (u - v) = actualFirstOrder A B u - actualFirstOrder A B v := by
  funext x
  have hd : fderiv ℝ (u - v) x = fderiv ℝ u x - fderiv ℝ v x :=
    fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)
  simp only [actualFirstOrder, hd, sub_apply, Pi.sub_apply,
    map_sub, Finset.sum_sub_distrib]
  abel

private theorem tsupport_sub_subset {u v : E4 → C4} {K : Set E4} (hK : IsClosed K)
    (hu : tsupport u ⊆ K) (hv : tsupport v ⊆ K) : tsupport (u - v) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  exact hx (by simp [image_eq_zero_of_notMem_tsupport (fun hx => h (hu hx)),
    image_eq_zero_of_notMem_tsupport (fun hx => h (hv hx))])

private theorem cauchy_of_row_estimate (J G : ℕ → L2C) (C : ℝ) (hC : 0 ≤ C)
    (hG : CauchySeq G) (h : ∀ n m, dist (J n) (J m) ≤ C * dist (G n) (G m)) :
    CauchySeq J := by
  rw [Metric.cauchySeq_iff] at hG ⊢
  intro ε hε
  have hC' : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := hG (ε / (C + 1)) (div_pos hε hC')
  refine ⟨N, fun n hn m hm => (h n m).trans_lt ?_⟩
  calc
    C * dist (G n) (G m) ≤ (C + 1) * dist (G n) (G m) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < ε := by
      have ht := mul_lt_mul_of_pos_left (hN n hn m hm) hC'
      have he : (C + 1) * (ε / (C + 1)) = ε := by field_simp
      rwa [he] at ht

private theorem same_jet_closed {v : E4 → C4} (hv : MemLp v 2 volume)
    {m : ℕ → E4 → C4} (hm : ∀ n, ContDiff ℝ ∞ (m n))
    (hc : ∀ n, HasCompactSupport (m n)) (i : Fin 4)
    (V J : ℕ → L2C) (q : L2C)
    (hV : ∀ n, (V n : E4 → C4) =ᵐ[volume] m n)
    (hJ : ∀ n, (J n : E4 → C4) =ᵐ[volume] dx (m n) i)
    (hVl : Tendsto V atTop (𝓝 (hv.toLp v))) (hJl : Tendsto J atTop (𝓝 q)) :
    firstWeakJet v q i := by
  intro φ hφ hφc
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdp : MemLp (dx φ i) 2 volume :=
    (dx_smooth hφ i).continuous.memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  have hEq (n : ℕ) : inner ℂ (hp.toLp φ) (J n) = -inner ℂ (hdp.toLp _) (V n) := by
    rw [← Lp.toLp_coeFn (J n) (Lp.memLp (J n)), ← Lp.toLp_coeFn (V n) (Lp.memLp (V n)),
        ← integral_pair_lp hp, ← integral_pair_lp hdp]
    exact (firstWeakJet_congr (smooth_firstWeakJet (hm n) (hc n) i) (hV n).symm (hJ n).symm)
      φ hφ hφc
  have hlimJ := (tendsto_const_nhds (x := hp.toLp φ)).inner (𝕜 := ℂ) hJl
  have hlimV := ((tendsto_const_nhds (x := hdp.toLp (dx φ i))).inner (𝕜 := ℂ) hVl).neg
  rw [integral_pair_lp hp (Lp.memLp q), integral_pair_lp hdp hv,
    Lp.toLp_coeFn]
  exact tendsto_nhds_unique hlimJ (hlimV.congr (fun n => (hEq n).symm))

private theorem same_jet_support {K : Set E4} (hK : IsClosed K)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {D : ℕ → L2C} {d : ℕ → E4 → C4} {J : L2C} (hD : Tendsto D atTop (𝓝 J))
    (hd : ∀ n, (D n : E4 → C4) =ᵐ[volume] d n)
    (hs : ∀ n, tsupport (d n) ⊆ K + Metric.closedBall 0 (r n)) :
    ∀ᵐ x ∂volume, x ∉ K → J x = 0 := by
  obtain ⟨s, hmono, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hD).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 hd] with x hx hdx hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hnot
  have hnear : ∀ᶠ n in atTop, r (s n) < δ :=
    (hr.comp hmono.tendsto_atTop).eventually (gt_mem_nhds hδ)
  have hzero : ∀ᶠ n in atTop, D (s n) x = 0 := by
    filter_upwards [hnear] with n hn
    rw [hdx (s n)]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    obtain ⟨y, hy, z, hz, hxy⟩ := hs (s n) hmem
    have hdist : dist y x = ‖z‖ := by rw [← hxy, dist_comm, dist_eq_norm, add_sub_cancel_left]
    have hzn : ‖z‖ ≤ r (s n) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact hball (Metric.mem_ball.mpr (hdist ▸ hzn.trans_lt hn)) hy
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr' (hzero.mono (fun _ h => h.symm)))

theorem the_same_compact_weak_field_has_its_actual_first_jet :
    ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (B : E4 → C4 →L[ℂ] C4)
      (K : Set E4) (v g : E4 → C4) (C ε₀ : ℝ),
      (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
      ContDiff ℝ ∞ B → HasCompactSupport B →
      IsCompact K → Function.support v ⊆ K → Function.support g ⊆ K →
      MemLp v 2 volume → MemLp g 2 volume → weakFirstOrder A B v g →
      0 ≤ C → 0 < ε₀ →
      (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
        tsupport f ⊆ K + Metric.closedBall (0 : E4) ε₀ →
        ∀ (i : Fin 4)
          (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
          (hg : MemLp (actualFirstOrder A B f) 2 volume),
          ‖hD.toLp _‖ ≤ C * ‖hg.toLp _‖) →
      ∃ J : Fin 4 → Lp C4 2 volume,
        (∀ i, firstWeakJet v (J i) i) ∧
        (∀ i (hg : MemLp g 2 volume), ‖J i‖ ≤ C * ‖hg.toLp g‖) ∧
        (∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) := by
  intro A B K v g C ε₀ hA hB hcB hK hvK hgK hv hg hw hC hε hEstimate
  obtain ⟨k, V, G, _, _, _, _, _, hApprox, hVl, hGl⟩ :=
    FourCoordinateWeakDiracGraphApproximation.original_weak_dirac_compact_graph_approximation
      A B hA hB hcB K v g hK hvK hgK hv hg hw
  let r (n : ℕ) := ε₀ / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := div_pos hε (by positivity)
  have hrle (n : ℕ) : r n ≤ ε₀ :=
    div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr : Tendsto r atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).const_div_atTop ε₀
  have hr' : Tendsto r atTop (𝓝[Ioi (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall hrpos⟩
  let m (n : ℕ) (x : E4) := ∫ z : E4, k z • v (x - r n • z)
  have hm (n : ℕ) : ContDiff ℝ ∞ (m n) := (hApprox (r n) (hrpos n)).1
  have hmc (n : ℕ) : HasCompactSupport (m n) := (hApprox (r n) (hrpos n)).2.1
  have hms (n : ℕ) : tsupport (m n) ⊆ K + Metric.closedBall 0 (r n) :=
    (hApprox (r n) (hrpos n)).2.2.1
  have hmV (n : ℕ) : (V (r n) : E4 → C4) =ᵐ[volume] m n :=
    (hApprox (r n) (hrpos n)).2.2.2.2.2.1
  have hmG (n : ℕ) : (G (r n) : E4 → C4) =ᵐ[volume] actualFirstOrder A B (m n) :=
    (hApprox (r n) (hrpos n)).2.2.2.2.2.2
  have hmG_Lp (n : ℕ) : MemLp (actualFirstOrder A B (m n)) 2 volume :=
    (memLp_congr_ae (hmG n)).1 (Lp.memLp _)
  have hmG_eq (n : ℕ) : (hmG_Lp n).toLp _ = G (r n) :=
    Lp.ext ((hmG_Lp n).coeFn_toLp.trans (hmG n).symm)
  have hb (n : ℕ) : tsupport (m n) ⊆ K + Metric.closedBall 0 ε₀ :=
    (hms n).trans (add_subset_add Subset.rfl (Metric.closedBall_subset_closedBall (hrle n)))
  have hbClosed : IsClosed (K + Metric.closedBall (0 : E4) ε₀) :=
    (hK.add (isCompact_closedBall _ _)).isClosed
  have hdLp (i : Fin 4) (n : ℕ) : MemLp (dx (m n) i) 2 volume :=
    (dx_smooth (hm n) i).continuous.memLp_of_hasCompactSupport
      ((hmc n).fderiv_apply ℝ (S4StereographicMetric.basis i))
  let D (i : Fin 4) (n : ℕ) : L2C := (hdLp i n).toLp _
  have hDdiff (i : Fin 4) (n n' : ℕ) :
      dist (D i n) (D i n') ≤ C * dist (G (r n)) (G (r n')) := by
    have hD (x : E4) :
        dx (m n - m n') i x = dx (m n) i x - dx (m n') i x := by
      unfold dx
      rw [fderiv_sub ((hm n).differentiable (by simp) x) ((hm n').differentiable (by simp) x)]
      rfl
    have hDeq : dx (m n - m n') i = dx (m n) i - dx (m n') i := funext hD
    have hd : MemLp (dx (m n - m n') i) 2 volume := hDeq ▸ (hdLp i n).sub (hdLp i n')
    have hPeq := smooth_actual_sub A B (hm n) (hm n')
    have hP : MemLp (actualFirstOrder A B (m n - m n')) 2 volume :=
      hPeq ▸ (hmG_Lp n).sub (hmG_Lp n')
    have hDL : hd.toLp _ = D i n - D i n' := by
      rw [← (hdLp i n).toLp_sub (hdLp i n')]
      exact hd.toLp_congr _ (Eventually.of_forall hD)
    have hPL : hP.toLp _ = G (r n) - G (r n') := by
      rw [← hmG_eq n, ← hmG_eq n', ← (hmG_Lp n).toLp_sub (hmG_Lp n')]
      exact hP.toLp_congr _ (Eventually.of_forall (congrFun hPeq))
    simpa only [dist_eq_norm, hDL, hPL] using
      hEstimate (m n - m n') ((hm n).sub (hm n'))
        (tsupport_sub_subset hbClosed (hb n) (hb n')) i hd hP
  have hGlim : Tendsto (G ∘ r) atTop (𝓝 (hg.toLp g)) := hGl.comp hr'
  have hex (i : Fin 4) : ∃ J, Tendsto (D i) atTop (𝓝 J) :=
    cauchySeq_tendsto_of_complete
      (cauchy_of_row_estimate (D i) (G ∘ r) C hC hGlim.cauchySeq (hDdiff i))
  choose J hJ using hex
  refine ⟨J, ?_, ?_, ?_⟩
  · intro i
    exact same_jet_closed hv hm hmc i (V ∘ r) (D i) (J i) hmV
      (fun n => (hdLp i n).coeFn_toLp) (hVl.comp hr') (hJ i)
  · intro i hg'
    exact le_of_tendsto_of_tendsto' (hJ i).norm
      (tendsto_const_nhds.mul hGlim.norm) (fun n => by
        simpa only [D, dx, Function.comp_apply, hmG_eq] using hEstimate (m n) (hm n) (hb n) i (hdLp i n) (hmG_Lp n))
  · intro i
    exact same_jet_support hK.isClosed hr (hJ i) (fun n => (hdLp i n).coeFn_toLp) (fun n =>
      (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)).trans (hms n))

/-! Differentiate the tested equation using the smooth adjoint and its exact commutator. -/

private def pair (f g : E4 → C4) : ℂ := ∫ x, inner ℂ (f x) (g x)

private theorem pair_add_left {u w v : E4 → C4} (hu : MemLp u 2 volume)
    (hw : MemLp w 2 volume) (hv : MemLp v 2 volume) :
    pair (u + w) v = pair u v + pair w v := by
  simp only [pair, Pi.add_apply, inner_add_left]
  exact integral_add (integrable_pair hu hv) (integrable_pair hw hv)

private theorem pair_add_right {u v w : E4 → C4} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    pair u (v + w) = pair u v + pair u w := by
  simp only [pair, Pi.add_apply, inner_add_right]
  exact integral_add (integrable_pair hu hv) (integrable_pair hu hw)

private theorem pair_sub_right {u v w : E4 → C4} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    pair u (v - w) = pair u v - pair u w := by
  simp only [pair, Pi.sub_apply, inner_sub_right]
  exact integral_sub (integrable_pair hu hv) (integrable_pair hu hw)

private theorem pair_neg_left (u v : E4 → C4) : pair (-u) v = -pair u v := by
  simp only [pair, Pi.neg_apply, inner_neg_left, integral_neg]

private theorem pair_sum_left {ι : Type} (s : Finset ι) {M : ι → E4 → C4} {v : E4 → C4}
    (hM : ∀ i ∈ s, MemLp (M i) 2 volume) (hv : MemLp v 2 volume) :
    pair (fun x => ∑ i ∈ s, M i x) v = ∑ i ∈ s, pair (M i) v := by
  simp only [pair, sum_inner]
  exact integral_finsetSum _ (fun i hi => integrable_pair (hM i hi) hv)

private theorem pair_sum_right {ι : Type} (s : Finset ι) {M : ι → E4 → C4} {v : E4 → C4}
    (hM : ∀ i ∈ s, MemLp (M i) 2 volume) (hv : MemLp v 2 volume) :
    pair v (fun x => ∑ i ∈ s, M i x) = ∑ i ∈ s, pair v (M i) := by
  simp only [pair, inner_sum]
  exact integral_finsetSum _ (fun i hi => integrable_pair hv (hM i hi))

private theorem smooth_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f 2 volume :=
  h.continuous.memLp_of_hasCompactSupport hc

private theorem smooth_dx_lp {f : E4 → C4} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 4) : MemLp (dx f i) 2 volume :=
  smooth_lp (dx_smooth h i) (hc.fderiv_apply ℝ (S4StereographicMetric.basis i))

private theorem dx_compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hc : HasCompactSupport f) (i : Fin 4) : HasCompactSupport (dx f i) :=
  hc.fderiv_apply ℝ (S4StereographicMetric.basis i)

private theorem dx_add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 4) (x : E4) :
    dx (f + g) i x = dx f i x + dx g i x := by
  unfold dx
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem dx_neg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (i : Fin 4) (x : E4) : dx (-f) i x = -dx f i x := by
  unfold dx
  rw [fderiv_neg]
  rfl

private theorem dx_finSum {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E4 → F} {s : Finset ι} (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a))
    (i : Fin 4) (x : E4) :
    dx (fun y => ∑ a ∈ s, f a y) i x = ∑ a ∈ s, dx (f a) i x := by
  unfold dx
  rw [fderiv_fun_sum (fun a ha => (hf a ha).differentiable (by simp) x)]
  simp only [sum_apply]

private theorem dx_commute {f : E4 → C4} (hf : ContDiff ℝ ∞ f) (i j : Fin 4) (x : E4) :
    dx (dx f i) j x = dx (dx f j) i x := by
  have hs : ContDiffAt ℝ ∞ f x := hf.contDiffAt
  have h := hs.isSymmSndFDerivAt (by simp)
  have hcomp (a b : Fin 4) :
      dx (dx f a) b x =
        fderiv ℝ (fderiv ℝ f) x (S4StereographicMetric.basis b) (S4StereographicMetric.basis a) :=
    clm_dx (ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis a))
      (hf.fderiv_right (by simp)) b x
  rw [hcomp, hcomp]
  exact h.eq _ _

private theorem dx_adjoint_apply {M : E4 → Coeff ℂ} {φ : E4 → C4}
    (hM : ContDiff ℝ ∞ M) (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) :
    dx (fun x => (M x).adjoint (φ x)) j =
      (fun x => (M x).adjoint (dx φ j x)) + (fun x => (dx M j x).adjoint (φ x)) := by
  let restr := ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ
  let coef := restr.comp (adjointRealL ℂ)
  have hs : ContDiff ℝ ∞ (fun x => coef (M x)) := coef.contDiff.comp hM
  funext x
  change dx (fun y => coef (M y) (φ y)) j x = _
  have hcomp := clm_dx coef hM j x
  unfold dx at *
  rw [fderiv_clm_apply (hs.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  change (M x).adjoint (fderiv ℝ φ x (S4StereographicMetric.basis j)) +
    (fderiv ℝ (fun y => coef (M y)) x (S4StereographicMetric.basis j)) (φ x) = _
  rw [hcomp]
  rfl

private theorem dx_testAdj {A : Fin 4 → E4 → Coeff ℂ} {B : E4 → Coeff ℂ} {φ : E4 → C4}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B) (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) :
    dx (testAdj A B φ) j =
      testAdj A B (dx φ j) + testAdj (fun i => dx (A i) j) (dx B j) φ := by
  let F (i : Fin 4) (x : E4) := (A i x).adjoint (φ x)
  let U (i : Fin 4) (x : E4) := (A i x).adjoint (dx φ j x)
  let W (i : Fin 4) (x : E4) := (dx (A i) j x).adjoint (φ x)
  have hF (i : Fin 4) : ContDiff ℝ ∞ (F i) := adjoint_apply_smooth (hA i) hφ
  have hU (i : Fin 4) : ContDiff ℝ ∞ (U i) := adjoint_apply_smooth (hA i) (dx_smooth hφ j)
  have hW (i : Fin 4) : ContDiff ℝ ∞ (W i) := adjoint_apply_smooth (dx_smooth (hA i) j) hφ
  have hsum : ContDiff ℝ ∞ (fun x => ∑ i : Fin 4, dx (F i) i x) :=
    ContDiff.sum (fun i _ => dx_smooth (hF i) i)
  have hs : ∀ i x, dx (dx (F i) i) j x = dx (U i) i x + dx (W i) i x := by
    intro i x
    rw [dx_commute (hF i), dx_adjoint_apply (hA i) hφ j]
    exact dx_add (hU i) (hW i) i x
  funext x
  change dx (-(fun y => ∑ i : Fin 4, dx (F i) i y) + (fun y => (B y).adjoint (φ y))) j x = _
  have hneg : ContDiff ℝ ∞ (-(fun x => ∑ i : Fin 4, dx (F i) i x)) := hsum.neg
  rw [dx_add hneg (adjoint_apply_smooth hB hφ), dx_neg, dx_finSum (fun i _ => dx_smooth (hF i) i),
    dx_adjoint_apply hB hφ j]
  simp only [hs, Finset.sum_add_distrib, testAdj, U, W, Pi.add_apply]
  abel

private theorem apply_coefficient_Lp {M : E4 → Coeff ℂ} {u : E4 → C4}
    (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M) (hu : MemLp u 2 volume) :
    MemLp (fun x => M x (u x)) 2 volume := by
  obtain ⟨C, hC⟩ := hc.bddAbove_image hM.continuous.norm.continuousOn
  have hBound (x : E4) : ‖M x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport M
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, le_max_right]
  refine hu.of_le_mul ?_ (Eventually.of_forall fun x =>
    ((M x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)))
  have he : Continuous (fun p : Coeff ℂ × C4 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact he.comp_aestronglyMeasurable (hM.continuous.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)

private theorem weak_pair_adjoint {A : Fin 4 → E4 → Coeff ℂ} {B : E4 → Coeff ℂ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i))
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    {u : E4 → C4} (hu : MemLp u 2 volume) {U : Fin 4 → E4 → C4}
    (hU : ∀ i, MemLp (U i) 2 volume ∧ firstWeakJet u (U i) i)
    {φ : E4 → C4} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pair (testAdj A B φ) u =
      pair φ (fun x => (∑ i, A i x (U i x)) + B x (u x)) := by
  let T (i : Fin 4) (x : E4) := (A i x).adjoint (φ x)
  let T0 (x : E4) := (B x).adjoint (φ x)
  let P (i : Fin 4) (x : E4) := A i x (U i x)
  let P0 (x : E4) := B x (u x)
  have hT (i : Fin 4) : ContDiff ℝ ∞ (T i) := adjoint_apply_smooth (hA i).1 hφ
  have hTc (i : Fin 4) : HasCompactSupport (T i) := adjoint_apply_compact (A i) hc
  have ht := fun i => smooth_dx_lp (hT i) (hTc i) i
  have hp (i : Fin 4) : MemLp (P i) 2 volume :=
    apply_coefficient_Lp (hA i).1 (hA i).2 (hU i).1
  have hh (i : Fin 4) : -pair (dx (T i) i) u = pair φ (P i) := by
    calc
      _ = pair (T i) (U i) := ((hU i).2 _ (hT i) (hTc i)).symm
      _ = _ := by
        unfold pair
        congr 1
        funext x
        exact ContinuousLinearMap.adjoint_inner_left (A i x) (U i x) (φ x)
  have h0 : pair T0 u = pair φ P0 := by
    unfold pair
    congr 1
    funext x
    exact ContinuousLinearMap.adjoint_inner_left (B x) (u x) (φ x)
  change pair (-(fun x => ∑ i : Fin 4, dx (T i) i x) + T0) u =
    pair φ ((fun x => ∑ i : Fin 4, P i x) + P0)
  have hTl : MemLp (-(fun x => ∑ i : Fin 4, dx (T i) i x)) 2 volume :=
    (memLp_finsetSum' Finset.univ (fun i _ => ht i)).neg
  have hPl : MemLp (fun x => ∑ i : Fin 4, P i x) 2 volume :=
    memLp_finsetSum' Finset.univ (fun i _ => hp i)
  have hT0 : MemLp T0 2 volume :=
    smooth_lp (adjoint_apply_smooth hB hφ) (adjoint_apply_compact B hc)
  have hP0 : MemLp P0 2 volume := apply_coefficient_Lp hB hBc hu
  rw [pair_add_left hTl hT0 hu, pair_neg_left, pair_sum_left _ (fun i _ => ht i) hu, h0,
    pair_add_right (smooth_lp hφ hc) hPl hP0, pair_sum_right _ (fun i _ => hp i) (smooth_lp hφ hc),
    ← Finset.sum_neg_distrib]
  simp only [hh]

private def rowCommutator (A : Fin 4 → E4 → Coeff ℂ) (B : E4 → Coeff ℂ)
    (u : E4 → C4) (U : Fin 4 → E4 → C4) (j : Fin 4) (x : E4) : C4 :=
  (∑ i, dx (A i) j x (U i x)) + dx B j x (u x)

theorem the_same_weak_row_has_its_actual_differentiated_commutator :
    ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (B : E4 → C4 →L[ℂ] C4)
      (v g : E4 → C4) (J : Fin 4 → E4 → C4) (j : Fin 4) (gj : E4 → C4),
      (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
      ContDiff ℝ ∞ B → HasCompactSupport B →
      MemLp v 2 volume → MemLp g 2 volume → MemLp gj 2 volume →
      (∀ i, MemLp (J i) 2 volume ∧ firstWeakJet v (J i) i) →
      firstWeakJet g gj j → weakFirstOrder A B v g →
      let d := S4StereographicMetric.basis j
      let r := fun x => gj x -
        (∑ i : Fin 4, (fderiv ℝ (A i) x d) (J i x)) - (fderiv ℝ B x d) (v x)
      MemLp r 2 volume ∧ weakFirstOrder A B (J j) r := by
  intro A B v g J j gj hA hB hBc hv hg hgj hJ hG hrow d r
  let T := rowCommutator A B v J j
  have hr : r = gj - T := funext (fun x => by simp only [r, T, d, rowCommutator, Pi.sub_apply, sub_add_eq_sub_sub])
  have hDA (i : Fin 4) : ContDiff ℝ ∞ (dx (A i) j) ∧ HasCompactSupport (dx (A i) j) :=
    ⟨dx_smooth (hA i).1 j, dx_compact (hA i).2 j⟩
  have hDB := dx_smooth hB j
  have hDBc := dx_compact hBc j
  have hsum : MemLp (fun x => ∑ i : Fin 4, dx (A i) j x (J i x)) 2 volume :=
    memLp_finsetSum' Finset.univ (fun i _ => apply_coefficient_Lp (hDA i).1 (hDA i).2 (hJ i).1)
  have hT : MemLp T 2 volume := hsum.add (apply_coefficient_Lp hDB hDBc hv)
  rw [hr]
  refine ⟨hgj.sub hT, ?_⟩
  intro φ hφ hc
  have hφL := smooth_lp hφ hc
  have htS := testAdj_smooth (fun i => (hA i).1) hB hφ
  have htC := testAdj_compact A B hc
  let p := testAdj A B (dx φ j)
  let q := testAdj (fun i => dx (A i) j) (dx B j) φ
  have hp := smooth_lp (testAdj_smooth (fun i => (hA i).1) hB (dx_smooth hφ j))
    (testAdj_compact A B (dx_compact hc j))
  have hq := smooth_lp (testAdj_smooth (fun i => (hDA i).1) hDB hφ)
    (testAdj_compact _ _ hc)
  refine ⟨integrable_pair hφL (hgj.sub hT), integrable_pair (smooth_lp htS htC) (hJ j).1, ?_⟩
  change pair φ (gj - T) = pair (testAdj A B φ) (J j)
  calc
    _ = pair φ gj - pair φ T := pair_sub_right hφL hgj hT
    _ = -pair (dx φ j) g - pair q v := by
      rw [show pair φ gj = -pair (dx φ j) g from hG φ hφ hc,
        show pair q v = pair φ T from weak_pair_adjoint hDA hDB hDBc hv hJ hφ hc]
    _ = -pair p v - pair q v := by
      rw [show pair (dx φ j) g = pair p v from (hrow _ (dx_smooth hφ j) (dx_compact hc j)).2.2]
    _ = -pair (dx (testAdj A B φ) j) v := by
      rw [dx_testAdj (fun i => (hA i).1) hB hφ, pair_add_left hp hq hv]
      change -pair p v - pair q v = -(pair p v + pair q v)
      abel
    _ = _ := ((hJ j).2 _ htS htC).symm

/-! Use the original compact set for each representative and for both differentiated equations. -/

private theorem pair_adjoint (M : E4 → Coeff ℂ) (φ u : E4 → C4) :
    pair (fun x => (M x).adjoint (φ x)) u = pair φ (fun x => M x (u x)) := by
  simp only [pair, ContinuousLinearMap.adjoint_inner_left]

private theorem firstWeakJet_coefficient {M : E4 → Coeff ℂ} {v V : E4 → C4} {k : Fin 4}
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M)
    (hv : MemLp v 2 volume) (hV : MemLp V 2 volume) (h : firstWeakJet v V k) :
    firstWeakJet (fun x => M x (v x))
      (fun x => dx M k x (v x) + M x (V x)) k := by
  intro φ hφ hc
  let F (x : E4) := (M x).adjoint (φ x)
  let U (x : E4) := (M x).adjoint (dx φ k x)
  let W (x : E4) := (dx M k x).adjoint (φ x)
  let u (x : E4) := dx M k x (v x)
  let w (x : E4) := M x (V x)
  have hF := adjoint_apply_smooth hM hφ
  have hFc := adjoint_apply_compact M hc
  have hU := smooth_lp (adjoint_apply_smooth hM (dx_smooth hφ k))
    (adjoint_apply_compact M (dx_compact hc k))
  have hW := smooth_lp (adjoint_apply_smooth (dx_smooth hM k) hφ)
    (adjoint_apply_compact _ hc)
  have hu := apply_coefficient_Lp (dx_smooth hM k) (dx_compact hMc k) hv
  have hw := apply_coefficient_Lp hM hMc hV
  have hEq : pair F V = -pair (dx F k) v := h F hF hFc
  change pair φ (u + w) = -pair (dx φ k) (fun x => M x (v x))
  rw [pair_add_right (smooth_lp hφ hc) hu hw,
    ← pair_adjoint (dx M k) φ v, ← pair_adjoint M φ V, ← pair_adjoint M (dx φ k) v]
  change pair W v + pair F V = -pair U v
  rw [hEq]
  have hderiv : dx F k = U + W := dx_adjoint_apply hM hφ k
  rw [hderiv, pair_add_left hU hW hv]
  abel

private theorem firstWeakJet_sub {f g F G : E4 → C4} {k : Fin 4}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (h₁ : firstWeakJet f F k) (h₂ : firstWeakJet g G k) :
    firstWeakJet (f - g) (F - G) k := by
  intro φ hφ hc
  change pair φ (F - G) = -pair (dx φ k) (f - g)
  rw [pair_sub_right (smooth_lp hφ hc) hF hG, pair_sub_right (smooth_dx_lp hφ hc k) hf hg,
    show pair φ F = -pair (dx φ k) f from h₁ φ hφ hc,
    show pair φ G = -pair (dx φ k) g from h₂ φ hφ hc]
  abel

private theorem firstWeakJet_sum {ι : Type} {s : Finset ι} {f F : ι → E4 → C4} {k : Fin 4}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) (hF : ∀ i ∈ s, MemLp (F i) 2 volume)
    (h : ∀ i ∈ s, firstWeakJet (f i) (F i) k) :
    firstWeakJet (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, F i x) k := by
  intro φ hφ hc
  change pair φ (fun x => ∑ i ∈ s, F i x) = -pair (dx φ k) (fun x => ∑ i ∈ s, f i x)
  rw [pair_sum_right s hF (smooth_lp hφ hc), pair_sum_right s hf (smooth_dx_lp hφ hc k),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i hi => h i hi φ hφ hc)

private def corrected (A : Fin 4 → E4 → Coeff ℂ) (B : E4 → Coeff ℂ)
    (u : E4 → C4) (U : Fin 4 → E4 → C4) (g : E4 → C4) (j : Fin 4) (x : E4) : C4 :=
  g x - (∑ i, dx (A i) j x (U i x)) - dx B j x (u x)

private theorem corrected_support {A : Fin 4 → E4 → Coeff ℂ} {B : E4 → Coeff ℂ}
    {u : E4 → C4} {U : Fin 4 → E4 → C4} {g : E4 → C4} {K : Set E4}
    (hu : Function.support u ⊆ K) (hU : ∀ i, Function.support (U i) ⊆ K)
    (hg : Function.support g ⊆ K) (j : Fin 4) :
    Function.support (corrected A B u U g j) ⊆ K := by
  intro x hx
  by_contra hn
  have hu0 : u x = 0 := not_not.mp (fun h => hn (hu h))
  have hU0 (i : Fin 4) : U i x = 0 := not_not.mp (fun h => hn (hU i h))
  have hg0 : g x = 0 := not_not.mp (fun h => hn (hg h))
  exact hx (by simp only [corrected, hu0, hU0, hg0, map_zero, Finset.sum_const_zero, sub_zero])

private def twiceCorrected (A : Fin 4 → E4 → Coeff ℂ) (B : E4 → Coeff ℂ)
    (v V : E4 → C4) (U W : Fin 4 → E4 → C4) (h : E4 → C4) (j k : Fin 4) (x : E4) : C4 :=
  h x - (∑ i, (dx (dx (A i) j) k x (U i x) + dx (A i) j x (W i x))) -
    (dx (dx B j) k x (v x) + dx B j x (V x))

private theorem twice_corrected_jet {A : Fin 4 → E4 → Coeff ℂ} {B : E4 → Coeff ℂ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i))
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    {v V g h : E4 → C4} {U W : Fin 4 → E4 → C4} {j k : Fin 4}
    (hv : MemLp v 2 volume) (hV : MemLp V 2 volume) (hvV : firstWeakJet v V k)
    (hU : ∀ i, MemLp (U i) 2 volume)
    (hW : ∀ i, MemLp (W i) 2 volume ∧ firstWeakJet (U i) (W i) k)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (hgh : firstWeakJet g h k) :
    MemLp (twiceCorrected A B v V U W h j k) 2 volume ∧
      firstWeakJet (corrected A B v U g j) (twiceCorrected A B v V U W h j k) k := by
  let applyM (M : E4 → Coeff ℂ) (u : E4 → C4) (x : E4) := M x (u x)
  let derivative (M : E4 → Coeff ℂ) (u w : E4 → C4) (x : E4) :=
    dx M k x (u x) + M x (w x)
  let M (i : Fin 4) := dx (A i) j
  let N := dx B j
  have hs (i : Fin 4) := dx_smooth (hA i).1 j
  have hc (i : Fin 4) := dx_compact (hA i).2 j
  have hsN := dx_smooth hB j
  have hcN := dx_compact hBc j
  have hL (i : Fin 4) : MemLp (applyM (M i) (U i)) 2 volume :=
    apply_coefficient_Lp (hs i) (hc i) (hU i)
  have hL' (i : Fin 4) : MemLp (derivative (M i) (U i) (W i)) 2 volume :=
    (apply_coefficient_Lp (dx_smooth (hs i) k) (dx_compact (hc i) k) (hU i)).add
      (apply_coefficient_Lp (hs i) (hc i) (hW i).1)
  have hN : MemLp (applyM N v) 2 volume := apply_coefficient_Lp hsN hcN hv
  have hN' : MemLp (derivative N v V) 2 volume :=
    (apply_coefficient_Lp (dx_smooth hsN k) (dx_compact hcN k) hv).add
      (apply_coefficient_Lp hsN hcN hV)
  have hsum := memLp_finsetSum' Finset.univ (fun i _ => hL i)
  have hsum' := memLp_finsetSum' Finset.univ (fun i _ => hL' i)
  have hsumJet := firstWeakJet_sum (s := Finset.univ) (fun i _ => hL i) (fun i _ => hL' i)
    (fun i _ => firstWeakJet_coefficient (hs i) (hc i) (hU i) (hW i).1 (hW i).2)
  exact ⟨(hh.sub hsum').sub hN',
    firstWeakJet_sub (hg.sub hsum) hN (hh.sub hsum') hN'
      (firstWeakJet_sub hg hsum hh hsum' hgh hsumJet)
      (firstWeakJet_coefficient hsN hcN hv hV hvV)⟩

private theorem twice_corrected_support {A : Fin 4 → E4 → Coeff ℂ} {B : E4 → Coeff ℂ}
    {v V h : E4 → C4} {U W : Fin 4 → E4 → C4} {K : Set E4}
    (hv : Function.support v ⊆ K) (hV : Function.support V ⊆ K)
    (hU : ∀ i, Function.support (U i) ⊆ K) (hW : ∀ i, Function.support (W i) ⊆ K)
    (hh : Function.support h ⊆ K) (j k : Fin 4) :
    Function.support (twiceCorrected A B v V U W h j k) ⊆ K := by
  intro x hx
  by_contra hn
  have hv0 : v x = 0 := not_not.mp (fun h => hn (hv h))
  have hV0 : V x = 0 := not_not.mp (fun h => hn (hV h))
  have hU0 (i : Fin 4) : U i x = 0 := not_not.mp (fun h => hn (hU i h))
  have hW0 (i : Fin 4) : W i x = 0 := not_not.mp (fun h => hn (hW i h))
  have hh0 : h x = 0 := not_not.mp (fun h => hn (hh h))
  exact hx (by simp only [twiceCorrected, hv0, hV0, hU0, hW0, hh0,
    map_zero, zero_add, Finset.sum_const_zero, sub_zero])

private theorem literal_jet_on_buffer {K : Set E4} (hK : IsCompact K)
    (J : L2C) (hJ : ∀ᵐ x ∂volume, x ∉ K → J x = 0) :
    MemLp (K.indicator J) 2 volume ∧
    Function.support (K.indicator J) ⊆ K ∧ (J : E4 → C4) =ᵐ[volume] K.indicator J := by
  classical
  refine ⟨(Lp.memLp J).indicator hK.measurableSet, ?_, ?_⟩
  · intro x h
    by_contra hx
    exact h (indicator_of_notMem hx _)
  · filter_upwards [hJ] with x hx
    by_cases hk : x ∈ K
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk, hx hk]

theorem the_same_original_compact_coulomb_field_has_its_actual_h2_h3_jets :
    ∀ (A : Fin 4 → E4 → C4 →L[ℂ] C4) (B : E4 → C4 →L[ℂ] C4)
      (K : Set E4) (v g : E4 → C4) (G : Fin 4 → E4 → C4)
      (H : Fin 4 → Fin 4 → E4 → C4) (C ε₀ : ℝ),
      (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
      ContDiff ℝ ∞ B → HasCompactSupport B → IsCompact K →
      Function.support v ⊆ K → Function.support g ⊆ K →
      MemLp v 2 volume → MemLp g 2 volume → weakFirstOrder A B v g →
      (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
        firstWeakJet g (G j) j) →
      (∀ j k, Function.support (H j k) ⊆ K ∧ MemLp (H j k) 2 volume ∧
        firstWeakJet (G j) (H j k) k) →
      0 ≤ C → 0 < ε₀ →
      (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
        tsupport f ⊆ K + Metric.closedBall (0 : E4) ε₀ →
        ∀ (i : Fin 4)
          (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
          (hg : MemLp (actualFirstOrder A B f) 2 volume),
          ‖hD.toLp _‖ ≤ C * ‖hg.toLp _‖) →
      ∃ (J : Fin 4 → Lp C4 2 volume) (D : Fin 4 → Fin 4 → Lp C4 2 volume)
        (Q : Fin 4 → Fin 4 → Fin 4 → Lp C4 2 volume),
        (∀ i, firstWeakJet v (J i) i) ∧
        (∀ i j, firstWeakJet (J i) (D i j) j) ∧
        (∀ i j k, firstWeakJet (D i j) (Q i j k) k) ∧
        (∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) ∧
        (∀ i j, ∀ᵐ x ∂volume, x ∉ K → D i j x = 0) ∧
        (∀ i j k, ∀ᵐ x ∂volume, x ∉ K → Q i j k x = 0) := by
  classical
  intro A B K v g G H C ε₀ hA hB hBc hK hvK hgK hv hg hrow hG hH hC hε hEstimate
  obtain ⟨J, hJ, _, hJK⟩ := the_same_compact_weak_field_has_its_actual_first_jet
    A B K v g C ε₀ hA hB hBc hK hvK hgK hv hg hrow hC hε hEstimate
  let U (i : Fin 4) := K.indicator (J i : E4 → C4)
  have hu i := literal_jet_on_buffer hK (J i) (hJK i)
  have huJ (i : Fin 4) : MemLp (U i) 2 volume ∧ firstWeakJet v (U i) i :=
    ⟨(hu i).1, firstWeakJet_congr (hJ i) EventuallyEq.rfl (hu i).2.2⟩
  let r (j : Fin 4) := corrected A B v U (G j) j
  have hr (j : Fin 4) : MemLp (r j) 2 volume ∧ weakFirstOrder A B (U j) (r j) :=
    the_same_weak_row_has_its_actual_differentiated_commutator A B v g U j (G j)
      hA hB hBc hv hg (hG j).2.1 huJ (hG j).2.2 hrow
  have hrK (j : Fin 4) : Function.support (r j) ⊆ K :=
    corrected_support hvK (fun i => (hu i).2.1) (hG j).1 j
  have hD (j : Fin 4) : ∃ D : Fin 4 → L2C,
      (∀ k, firstWeakJet (U j) (D k) k) ∧ (∀ k, ∀ᵐ x ∂volume, x ∉ K → D k x = 0) := by
    obtain ⟨D, hDJ, _, hDK⟩ := the_same_compact_weak_field_has_its_actual_first_jet
      A B K (U j) (r j) C ε₀ hA hB hBc hK (hu j).2.1 (hrK j) (hu j).1
      (hr j).1 (hr j).2 hC hε hEstimate
    exact ⟨D, hDJ, hDK⟩
  choose D hD using hD
  let W (j k : Fin 4) := K.indicator (D j k : E4 → C4)
  have hw j k := literal_jet_on_buffer hK (D j k) ((hD j).2 k)
  have hwJ (j k : Fin 4) : MemLp (W j k) 2 volume ∧ firstWeakJet (U j) (W j k) k :=
    ⟨(hw j k).1, firstWeakJet_congr ((hD j).1 k) EventuallyEq.rfl (hw j k).2.2⟩
  let s (j k : Fin 4) := twiceCorrected A B v (U k) U (fun i => W i k) (H j k) j k
  have hs (j k : Fin 4) : MemLp (s j k) 2 volume ∧ firstWeakJet (r j) (s j k) k :=
    twice_corrected_jet hA hB hBc hv (huJ k).1 (huJ k).2 (fun i => (huJ i).1)
      (fun i => hwJ i k) (hG j).2.1 (hH j k).2.1 (hH j k).2.2
  have hsK (j k : Fin 4) : Function.support (s j k) ⊆ K :=
    twice_corrected_support hvK (hu k).2.1 (fun i => (hu i).2.1)
      (fun i => (hw i k).2.1) (hH j k).1 j k
  have hQ (j k : Fin 4) : ∃ Q : Fin 4 → L2C,
      (∀ l, firstWeakJet (W j k) (Q l) l) ∧ (∀ l, ∀ᵐ x ∂volume, x ∉ K → Q l x = 0) := by
    let t := corrected A B (U j) (W j) (s j k) k
    have ht : MemLp t 2 volume ∧ weakFirstOrder A B (W j k) t :=
      the_same_weak_row_has_its_actual_differentiated_commutator A B (U j) (r j) (W j) k (s j k)
        hA hB hBc (hu j).1 (hr j).1 (hs j k).1 (hwJ j) (hs j k).2 (hr j).2
    have htK : Function.support t ⊆ K :=
      corrected_support (hu j).2.1 (fun i => (hw j i).2.1) (hsK j k) k
    obtain ⟨Q, hQJ, _, hQK⟩ := the_same_compact_weak_field_has_its_actual_first_jet
      A B K (W j k) t C ε₀ hA hB hBc hK (hw j k).2.1 htK (hw j k).1
      ht.1 ht.2 hC hε hEstimate
    exact ⟨Q, hQJ, hQK⟩
  choose Q hQ using hQ
  exact ⟨J, D, Q, hJ,
    (fun i j => firstWeakJet_congr ((hD i).1 j) (hu i).2.2.symm EventuallyEq.rfl),
    (fun i j k => firstWeakJet_congr ((hQ i j).1 k) (hw i j).2.2.symm EventuallyEq.rfl),
    hJK, (fun i => (hD i).2), (fun i j => (hQ i j).2)⟩

/-! Return each real color component to the original AGY129 volume and test identity. -/

private def scalarTest (c : Color) : ℝ →L[ℝ] C4 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single c (1 : ℂ))

private def componentRe (c : Color) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Color => ℂ) c)

private theorem scalar_pair_re (c : Color) (a : ℝ) (z : C4) :
    (inner ℂ (scalarTest c a) z).re = (z c).re * a := by
  change (inner ℂ (a • EuclideanSpace.single c (1 : ℂ)) z).re = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, EuclideanSpace.inner_single_left]
  simp [mul_comm, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.mul_re]

private theorem component_lebesgue_weak {O : Set E4} {u J : E4 → C4} {i : Fin 4}
    (hu : MemLp u 2 volume) (hJ : MemLp J 2 volume) (hWeak : firstWeakJet u J i) (c : Color) :
    OriginalPhysicalCoulombHasItsSameLocalW16.lebesgueWeakJet O
      (fun x => (u x c).re) (fun x => (J x c).re) i := by
  intro φ hφ hc hO
  let F (x : E4) := scalarTest c (φ x)
  let D (x : E4) := scalarTest c (dx φ i x)
  have hF : ContDiff ℝ ∞ F := (scalarTest c).contDiff.comp hφ
  have hFc : HasCompactSupport F := compact_comp_clm (scalarTest c) hc
  have hD : dx F i = D := funext (clm_dx (scalarTest c) hφ i)
  have hLpD : MemLp D 2 volume := hD ▸ smooth_dx_lp hF hFc i
  have hIntJ := integrable_pair (smooth_lp hF hFc) hJ
  have hIntU := integrable_pair hLpD hu
  have hIntJ' : Integrable (fun x => (J x c).re * φ x) volume := by
    simpa only [Complex.reCLM_apply, F, scalar_pair_re] using Complex.reCLM.integrable_comp hIntJ
  have hIntU' : Integrable (fun x => (u x c).re * dx φ i x) volume := by
    simpa only [Complex.reCLM_apply, D, scalar_pair_re] using Complex.reCLM.integrable_comp hIntU
  have hEq := congrArg Complex.re (hWeak F hF hFc)
  change (∫ x, inner ℂ (F x) (J x)).re = (-(∫ x, inner ℂ (dx F i x) (u x))).re at hEq
  simp only [Complex.neg_re, congrFun hD] at hEq
  have hLeft := Complex.reCLM.integral_comp_comm hIntJ
  have hRight := Complex.reCLM.integral_comp_comm hIntU
  simp only [Complex.reCLM_apply, F, scalar_pair_re] at hLeft
  simp only [Complex.reCLM_apply, D, scalar_pair_re] at hRight
  have hφ0 (x : E4) (hx : x ∉ O) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (hO hx'))
  have hdφ0 (x : E4) (hx : x ∉ O) : dx φ i x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := dx φ i)
      (fun hx' => hx (hO (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i) hx')))
  have hRestrictJ :
      (∫ x in O, (J x c).re * φ x) = ∫ x, (J x c).re * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hφ0 x hx, mul_zero])
  have hRestrictU :
      (∫ x in O, (u x c).re * dx φ i x) = ∫ x, (u x c).re * dx φ i x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hdφ0 x hx, mul_zero])
  refine ⟨hIntJ'.restrict, hIntU'.restrict, ?_⟩
  change (∫ x in O, (J x c).re * φ x) = -(∫ x in O, (u x c).re * dx φ i x)
  rwa [hRestrictJ, hRestrictU, hLeft, hRight]

theorem the_same_real_higher_jets_satisfy_the_original_physical_weak_rows :
    ∀ (O : Set E4) (ρ : E4 → ℝ) (a b : ℝ), IsOpen O → ContDiffOn ℝ ∞ ρ O →
      0 < a → (∀ x ∈ O, a ≤ ρ x ∧ ρ x ≤ b) →
      ∀ (v : E4 → R4) (J : Fin 4 → Lp C4 2 volume)
        (D : Fin 4 → Fin 4 → Lp C4 2 volume) (Q : Fin 4 → Fin 4 → Fin 4 → Lp C4 2 volume),
        MemLp v 2 volume →
        (∀ i, firstWeakJet (realToComplex ∘ v) (J i) i) →
        (∀ i j, firstWeakJet (J i) (D i j) j) →
        (∀ i j k, firstWeakJet (D i j) (Q i j k) k) →
        let μ := OriginalPhysicalCoulombHasItsSameLocalW16.physicalVolume O ρ
        let jet := OriginalPhysicalCoulombHasItsSameLocalW16.physicalWeakJet O ρ
        ∀ c : Fin 2 × Fin 2,
          (∀ i, MemLp (fun x => (J i x c).re) 2 μ ∧
            jet (fun x => v x c) (fun x => (J i x c).re) i) ∧
          (∀ i j, MemLp (fun x => (D i j x c).re) 2 μ ∧
            jet (fun x => (J i x c).re) (fun x => (D i j x c).re) j) ∧
          (∀ i j k, MemLp (fun x => (Q i j k x c).re) 2 μ ∧
            jet (fun x => (D i j x c).re) (fun x => (Q i j k x c).re) k) := by
  intro O ρ a b hO hρ ha hab v J D Q hv hJ hD hQ μ jet c
  have hReturn := OriginalPhysicalCoulombHasItsSameLocalW16.the_same_physical_density_preserves_the_actual_weak_jet
    O ρ a b hO hρ ha hab
  have hTransfer {u P : E4 → C4} {i : Fin 4} (hu : MemLp u 2 volume)
      (hP : MemLp P 2 volume) (h : firstWeakJet u P i) :
      MemLp (fun x => (P x c).re) 2 μ ∧ jet (fun x => (u x c).re) (fun x => (P x c).re) i :=
    ⟨(hReturn.2.2.1 _ 2).2
      ((hP.continuousLinearMap_comp (componentRe c)).mono_measure Measure.restrict_le_self),
      (hReturn.2.2.2.2.2 _ _ i).2 (component_lebesgue_weak hu hP h c)⟩
  have hvC : MemLp (realToComplex ∘ v) 2 volume := hv.continuousLinearMap_comp liftL
  exact ⟨fun i => hTransfer hvC (Lp.memLp (J i)) (hJ i),
    fun i j => hTransfer (Lp.memLp (J i)) (Lp.memLp (D i j)) (hD i j),
    fun i j k => hTransfer (Lp.memLp (D i j)) (Lp.memLp (Q i j k)) (hQ i j k)⟩

end KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
