import KnotHolonomy.FullContracts20261013.FloerGeometricContracts
import KnotHolonomy.FullContracts20261013.HonestLift
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementRegularity
import KnotHolonomy.Dots.Development.ManifoldConnections.CurvatureTensor
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.OrientedIntegral
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

noncomputable section
open Set Function
open scoped ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
universe u

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic


section DifferenceAlgebra
variable {E : Type u} [AddCommGroup E]

/-- Positive translation difference at the literal Banach base, not a jet. -/
def delta (h : E) (f : E → ℝ) (x : E) : ℝ := f (x+h)-f x

def second (f : E → ℝ) (a b : E) : E → ℝ := delta a (delta b f)
def third (f : E → ℝ) (a b c : E) : E → ℝ := delta a (second f b c)
def fourth (f : E → ℝ) (a b c d : E) : E → ℝ := delta a (third f b c d)

theorem delta_add_step (f : E → ℝ) (a b x : E) :
    delta (a+b) f x = delta a f x + delta b f x + second f a b x := by
  unfold second delta
  rw [← add_assoc]
  ring

theorem second_swap (f : E → ℝ) (a b x : E) : second f a b x = second f b a x := by
  unfold second delta
  rw [add_right_comm x a b]
  ring

theorem third_swap01 (f : E → ℝ) (a b c x : E) :
    third f a b c x = third f b a c x :=
  second_swap (delta c f) a b x

theorem third_swap12 (f : E → ℝ) (a b c x : E) :
    third f a b c x = third f a c b x := by
  change delta a (second f b c) x = delta a (second f c b) x
  have e : second f b c = second f c b := funext (second_swap f b c)
  rw [e]

theorem third_base_independent {f : E → ℝ}
    (h : ∀ x a b c d, fourth f a b c d x = 0) (a b c x : E) :
    third f a b c x = third f a b c 0 := by
  have hx := h 0 x a b c
  change third f a b c (0+x)-third f a b c 0 = 0 at hx
  rw [zero_add] at hx
  exact sub_eq_zero.mp hx

theorem third_add0 {f : E → ℝ}
    (h : ∀ x a b c d, fourth f a b c d x = 0) (a a' b c x : E) :
    third f (a+a') b c x = third f a b c x + third f a' b c x := by
  have hh := delta_add_step (second f b c) a a' x
  change third f (a+a') b c x =
    third f a b c x + third f a' b c x + fourth f a a' b c x at hh
  rwa [h x a a' b c,add_zero] at hh

theorem third_add1 {f : E → ℝ}
    (h : ∀ x a b c d, fourth f a b c d x = 0) (a b b' c x : E) :
    third f a (b+b') c x = third f a b c x + third f a b' c x := by
  rw [third_swap01 f a (b+b') c x,third_add0 h,third_swap01 f b a c x,third_swap01 f b' a c x]

theorem third_add2 {f : E → ℝ}
    (h : ∀ x a b c d, fourth f a b c d x = 0) (a b c c' x : E) :
    third f a b (c+c') x = third f a b c x + third f a b c' x := by
  rw [third_swap12 f a b (c+c') x,third_add1 h,third_swap12 f a c b x,third_swap12 f a c' b x]

theorem second_base_independent {f : E → ℝ}
    (h : ∀ x a b c, third f a b c x = 0) (a b x : E) :
    second f a b x = second f a b 0 := by
  have hx := h 0 x a b
  change second f a b (0+x)-second f a b 0 = 0 at hx
  rw [zero_add] at hx
  exact sub_eq_zero.mp hx

theorem second_add0 {f : E → ℝ}
    (h : ∀ x a b c, third f a b c x = 0) (a a' b x : E) :
    second f (a+a') b x = second f a b x + second f a' b x := by
  have hh := delta_add_step (delta b f) a a' x
  change second f (a+a') b x =
    second f a b x + second f a' b x + third f a a' b x at hh
  rwa [h x a a' b,add_zero] at hh

theorem second_add1 {f : E → ℝ}
    (h : ∀ x a b c, third f a b c x = 0) (a b b' x : E) :
    second f a (b+b') x = second f a b x + second f a b' x := by
  rw [second_swap f a (b+b') x,second_add0 h,second_swap f b a x,second_swap f b' a x]

theorem delta_base_independent {f : E → ℝ}
    (h : ∀ x a b, second f a b x = 0) (a x : E) : delta a f x = delta a f 0 := by
  have hx := h 0 x a
  change delta a f (0+x)-delta a f 0 = 0 at hx
  rw [zero_add] at hx
  exact sub_eq_zero.mp hx

theorem delta_step_additive {f : E → ℝ}
    (h : ∀ x a b, second f a b x = 0) (a b x : E) :
    delta (a+b) f x = delta a f x + delta b f x := by
  rw [delta_add_step,h x a b,add_zero]

theorem third_sub (f g : E → ℝ) (a b c x : E) :
    third (f-g) a b c x = third f a b c x-third g a b c x := by
  simp only [third,second,delta,Pi.sub_apply]
  ring

theorem second_sub (f g : E → ℝ) (a b x : E) :
    second (f-g) a b x = second f a b x-second g a b x := by
  simp only [second,delta,Pi.sub_apply]
  ring

theorem third_diag (T : E → E → E → ℝ)
    (h₀ : ∀ a a' b c, T (a+a') b c = T a b c+T a' b c)
    (h₁ : ∀ a b b' c, T a (b+b') c = T a b c+T a b' c)
    (h₂ : ∀ a b c c', T a b (c+c') = T a b c+T a b c')
    (a b c x : E) :
    third (fun y => T y y y) a b c x =
      T a b c + T a c b + T b a c + T b c a + T c a b + T c b a := by
  simp only [third,second,delta,h₀,h₁,h₂]
  ring

theorem second_diag (B : E → E → ℝ)
    (h₀ : ∀ a a' b, B (a+a') b = B a b+B a' b)
    (h₁ : ∀ a b b', B a (b+b') = B a b+B a b')
    (a b x : E) :
    second (fun y => B y y) a b x = B a b+B b a := by
  simp only [second,delta,h₀,h₁]
  ring

end DifferenceAlgebra

section NativePointChart
open Filter Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration ChernSimonsFunctional
open SingularAnalysis SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open scoped Manifold Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {K : Representative}

private theorem matrixCoreAdd (a b : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    matrixOneForm (a+b) p = matrixOneForm a p+matrixOneForm b p := by
  apply ContinuousLinearMap.ext
  intro u
  change toMatrix (a p u+b p u) = toMatrix (a p u)+toMatrix (b p u)
  exact toMatrix.map_add _ _

private theorem matrixCoreScale (c : ℝ) (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    matrixOneForm (c • a) p = c • matrixOneForm a p := by
  apply ContinuousLinearMap.ext
  intro u
  change toMatrix (c • a p u) = c • toMatrix (a p u)
  exact toMatrix.map_smul c _

private theorem chartFormAdd
    (B C : TangentMatrixForm (𝓡 3) (M := Complement K)) (p : Complement K) :
    complementChartForm K (fun y => B y+C y) p =
      complementChartForm K B p+complementChartForm K C p := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem chartFormScale (t : ℝ)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (p : Complement K) :
    complementChartForm K (fun y => t • B y) p = t • complementChartForm K B p := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rfl

private def actualTimeLinear (z₀ : Circle) (p : Complement K) (i : Fin 3)
    (a : ConeSmoothOneForm K HilbertSU2) : Matrix2 :=
  (1/2 : ℝ) • matrixOneForm a p (complementCoordinateFrame K z₀ p (Pi.single i 1))

private theorem actualTimeLinear_add (z₀ : Circle) (p : Complement K) (i : Fin 3)
    (a b : ConeSmoothOneForm K HilbertSU2) :
    actualTimeLinear z₀ p i (a+b) = actualTimeLinear z₀ p i a+actualTimeLinear z₀ p i b := by
  simp only [actualTimeLinear,matrixCoreAdd,Pi.add_apply,ContinuousLinearMap.add_apply,smul_add]

theorem actual_original_affine_temporal_curvature_is_its_linear_read
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ) (a : Core K n ell hn A k)
    (z₀ : Circle) (t : ℝ) (p : Complement K) (i : Fin 3) :
    HonestLift.temporalCurvatureCoefficient z₀ (affineNativeFamily K n ell hn A k a) t p i =
      actualTimeLinear z₀ p i a.val := by
  let w := complementCoordinateFrame K z₀ p (Pi.single i 1)
  have hfun : (fun s : ℝ => coefficient z₀ (affineNativeFamily K n ell hn A k a s) i p) =
      (fun s : ℝ => A.val p w + ((s+1)/2) • matrixOneForm a.val p w) := by
    funext s
    change A.val p w+matrixOneForm (((s+1)/2) • a.val) p w =
      A.val p w+((s+1)/2) • matrixOneForm a.val p w
    simp only [matrixCoreScale,ContinuousLinearMap.smul_apply]
  unfold HonestLift.temporalCurvatureCoefficient
  rw [hfun]
  have ht : HasDerivAt (fun s : ℝ => (s+1)/2) (1/2) t :=
    ((hasDerivAt_id t).add_const 1).div_const 2
  exact ((ht.smul_const (matrixOneForm a.val p w)).const_add (A.val p w)).deriv

private def Dchart
    (f : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2)
    (x u v : ComplementCoordinates) : Matrix2 :=
  (fderiv ℝ f x u) v - (fderiv ℝ f x v) u

private theorem Dchart_add
    (f g : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2)
    (x u v : ComplementCoordinates)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Dchart (f+g) x u v = Dchart f x u v+Dchart g x u v := by
  simp only [Dchart,fderiv_add hf hg,ContinuousLinearMap.add_apply]
  abel

private def actualV (K : Representative) (p : Complement K) (z₀ : Circle)
    (i : Fin 3) : ComplementCoordinates :=
  chartVelocity K p p (complementCoordinateFrame K z₀ p (Pi.single i 1))

private def chartBase (A : SmoothConnection K) (p : Complement K) :=
  complementChartForm K A.val p

private def chartPert (p : Complement K) (t : ℝ) (a : ConeSmoothOneForm K HilbertSU2) :=
  complementChartForm K (matrixOneForm (((t+1)/2) • a)) p

private theorem chartPert_add (p : Complement K) (t : ℝ)
    (a b : ConeSmoothOneForm K HilbertSU2) :
    chartPert p t (a+b) = chartPert p t a+chartPert p t b := by
  unfold chartPert
  let c : ℝ := (t+1)/2
  have h : matrixOneForm (c • (a+b)) =
      (fun y => matrixOneForm (c • a) y+matrixOneForm (c • b) y) := by
    funext y
    simp only [matrixCoreScale,matrixCoreAdd,smul_add]
  change complementChartForm K (matrixOneForm (c • (a+b))) p = _
  rw [h,chartFormAdd]

private theorem chartBase_differentiable (A : SmoothConnection K) (p : Complement K) :
    DifferentiableAt ℝ (chartBase A p) (extChartAt (𝓡 3) p p) := by
  have h : ContDiffAt ℝ ∞ (chartBase A p) (extChartAt (𝓡 3) p p) :=
    complementChartForm_contDiffAt K A.val A.property.2 p (mem_extChartAt_target p)
  exact h.differentiableAt (by simp)

private theorem chartPert_differentiable (p : Complement K) (t : ℝ)
    (a : ConeSmoothOneForm K HilbertSU2) :
    DifferentiableAt ℝ (chartPert p t a) (extChartAt (𝓡 3) p p) := by
  have h : ContDiffAt ℝ ∞ (chartPert p t a) (extChartAt (𝓡 3) p p) :=
    complementChartForm_contDiffAt K _ (matrixOneForm_smooth _) p (mem_extChartAt_target p)
  exact h.differentiableAt (by simp)

private def nativeSpatial0 (A : SmoothConnection K) (p : Complement K)
    (u v : ComplementCoordinates) :=
  matrixFormCurvature (chartBase A p) (extChartAt (𝓡 3) p p) u v

private def nativeSpatial1 (A : SmoothConnection K) (p : Complement K)
    (t : ℝ) (u v : ComplementCoordinates) (a : ConeSmoothOneForm K HilbertSU2) : Matrix2 :=
  let x := extChartAt (𝓡 3) p p
  let B := chartBase A p x
  let H := chartPert p t a
  Dchart H x u v + (B u * H x v + H x u * B v - (B v * H x u + H x v * B u))

private def nativeSpatial2 (p : Complement K) (t : ℝ) (u v : ComplementCoordinates)
    (a b : ConeSmoothOneForm K HilbertSU2) : Matrix2 :=
  let x := extChartAt (𝓡 3) p p
  chartPert p t a x u * chartPert p t b x v-chartPert p t a x v * chartPert p t b x u

private theorem nativeSpatial1_add (A : SmoothConnection K) (p : Complement K)
    (t : ℝ) (u v : ComplementCoordinates) (a b : ConeSmoothOneForm K HilbertSU2) :
    nativeSpatial1 A p t u v (a+b) = nativeSpatial1 A p t u v a+nativeSpatial1 A p t u v b := by
  have hD := Dchart_add (chartPert p t a) (chartPert p t b) (extChartAt (𝓡 3) p p) u v
    (chartPert_differentiable p t a) (chartPert_differentiable p t b)
  simp only [nativeSpatial1,chartPert_add,hD,
    Pi.add_apply,ContinuousLinearMap.add_apply,mul_add,add_mul]
  abel

private theorem nativeSpatial2_add0 (p : Complement K) (t : ℝ) (u v : ComplementCoordinates)
    (a b c : ConeSmoothOneForm K HilbertSU2) :
    nativeSpatial2 p t u v (a+b) c = nativeSpatial2 p t u v a c+nativeSpatial2 p t u v b c := by
  simp only [nativeSpatial2,chartPert_add,Pi.add_apply,ContinuousLinearMap.add_apply,add_mul]
  abel

private theorem nativeSpatial2_add1 (p : Complement K) (t : ℝ) (u v : ComplementCoordinates)
    (a b c : ConeSmoothOneForm K HilbertSU2) :
    nativeSpatial2 p t u v a (b+c) = nativeSpatial2 p t u v a b+nativeSpatial2 p t u v a c := by
  simp only [nativeSpatial2,chartPert_add,Pi.add_apply,ContinuousLinearMap.add_apply,mul_add]
  abel

theorem actual_original_affine_spatial_curvature_is_its_centered_quadratic_read
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ) (a : Core K n ell hn A k)
    (z₀ : Circle) (t : ℝ) (p : Complement K) (i j : Fin 3) :
    let u := actualV K p z₀ i
    let v := actualV K p z₀ j
    HonestLift.spatialCurvatureCoefficient z₀ (affineNativeFamily K n ell hn A k a) t p i j =
      nativeSpatial0 A p u v + nativeSpatial1 A p t u v a.val + nativeSpatial2 p t u v a.val a.val := by
  dsimp only [HonestLift.spatialCurvatureCoefficient]
  rw [complementCurvature_apply]
  let u := actualV K p z₀ i
  let v := actualV K p z₀ j
  change matrixFormCurvature (complementChartForm K
      (fun y => A.val y + matrixOneForm (((t+1)/2) • a.val) y) p) (extChartAt (𝓡 3) p p) u v =
    nativeSpatial0 A p u v+nativeSpatial1 A p t u v a.val+nativeSpatial2 p t u v a.val a.val
  rw [chartFormAdd]
  change matrixFormCurvature (chartBase A p+chartPert p t a.val) (extChartAt (𝓡 3) p p) u v = _
  simp only [matrixFormCurvature,nativeSpatial0,nativeSpatial1,nativeSpatial2,Dchart,
    fderiv_add (chartBase_differentiable A p) (chartPert_differentiable p t a.val),
    Pi.add_apply,ContinuousLinearMap.add_apply,mul_add,add_mul]
  abel



theorem original_actual_time_slot_exact :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (R : SmoothConnection K) (m : ℕ) (a : Core K ν ℓ hν R m)
  (z₀ : Circle) (u : ℝ) (p : Complement K) (i : Fin 3),
  HonestLift.temporalCurvatureCoefficient z₀ (affineNativeFamily K ν ℓ hν R m a) u p i =
    (1/2 : ℝ) • matrixOneForm a.val p (complementCoordinateFrame K z₀ p (Pi.single i 1)) := by
  intro K ν ℓ hν R m a z₀ u p i
  exact actual_original_affine_temporal_curvature_is_its_linear_read K ν ℓ hν R m a z₀ u p i

theorem original_actual_spatial_slot_exact :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (R : SmoothConnection K) (m : ℕ) (z₀ : Circle) (u : ℝ) (p : Complement K) (i j : Fin 3),
  let E := ConeSmoothOneForm K HilbertSU2
  ∃ (F₀ : Matrix2) (L : E → Matrix2) (B : E → E → Matrix2),
    (∀ f g, L (f+g) = L f+L g) ∧
    (∀ f g h, B (f+g) h = B f h+B g h) ∧
    (∀ f g h, B f (g+h) = B f g+B f h) ∧
    ∀ a : Core K ν ℓ hν R m,
      HonestLift.spatialCurvatureCoefficient z₀ (affineNativeFamily K ν ℓ hν R m a) u p i j =
        F₀ + L a.val + B a.val a.val := by
  intro K ν ℓ hν R m z₀ t p i j
  let u := actualV K p z₀ i
  let v := actualV K p z₀ j
  exact ⟨nativeSpatial0 R p u v,nativeSpatial1 R p t u v,nativeSpatial2 p t u v,
    nativeSpatial1_add R p t u v,nativeSpatial2_add0 p t u v,nativeSpatial2_add1 p t u v,
    fun a => actual_original_affine_spatial_curvature_is_its_centered_quadratic_read K ν ℓ hν R m a z₀ t p i j⟩

#print axioms original_actual_time_slot_exact
#print axioms original_actual_spatial_slot_exact

example :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (R : SmoothConnection K) (m : ℕ) (a : Core K ν ℓ hν R m)
  (z₀ : Circle) (u : ℝ) (p : Complement K) (i : Fin 3),
  HonestLift.temporalCurvatureCoefficient z₀ (affineNativeFamily K ν ℓ hν R m a) u p i =
    (1/2 : ℝ) • matrixOneForm a.val p (complementCoordinateFrame K z₀ p (Pi.single i 1)) :=
  original_actual_time_slot_exact

example :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (R : SmoothConnection K) (m : ℕ) (z₀ : Circle) (u : ℝ) (p : Complement K) (i j : Fin 3),
  let E := ConeSmoothOneForm K HilbertSU2
  ∃ (F₀ : Matrix2) (L : E → Matrix2) (B : E → E → Matrix2),
    (∀ f g, L (f+g) = L f+L g) ∧
    (∀ f g h, B (f+g) h = B f h+B g h) ∧
    (∀ f g h, B f (g+h) = B f g+B f h) ∧
    ∀ a : Core K ν ℓ hν R m,
      HonestLift.spatialCurvatureCoefficient z₀ (affineNativeFamily K ν ℓ hν R m a) u p i j =
        F₀ + L a.val + B a.val a.val :=
  original_actual_spatial_slot_exact

private theorem fourth_add {E : Type*} [AddCommGroup E]
    (f g : E → ℝ) (x a b c d : E) :
    fourth (f+g) a b c d x = fourth f a b c d x+fourth g a b c d x := by
  simp only [fourth,third,second,delta,Pi.add_apply]
  ring

private theorem fourth_additive {E : Type*} [AddCommGroup E]
    (L : E → ℝ) (hL : ∀ a b, L (a+b) = L a+L b) (x a b c d : E) :
    fourth L a b c d x = 0 := by
  simp only [fourth,third,second,delta,hL]
  ring

private theorem fourth_quadratic {E : Type*} [AddCommGroup E]
    (B : E → E → ℝ)
    (h0 : ∀ a b c, B (a+b) c = B a c+B b c)
    (h1 : ∀ a b c, B a (b+c) = B a b+B a c) (x a b c d : E) :
    fourth (fun y => B y y) a b c d x = 0 := by
  have he (y : E) := second_diag B h0 h1 c d y
  change (second (fun y => B y y) c d ((x+a)+b)-
      second (fun y => B y y) c d (x+a))-
    (second (fun y => B y y) c d (x+b)-
      second (fun y => B y y) c d x) = 0
  simp only [he,sub_self]

private theorem fourth_cubic {E : Type*} [AddCommGroup E]
    (T : E → E → E → ℝ)
    (h0 : ∀ a b c d, T (a+b) c d = T a c d+T b c d)
    (h1 : ∀ a b c d, T a (b+c) d = T a b d+T a c d)
    (h2 : ∀ a b c d, T a b (c+d) = T a b c+T a b d) (x a b c d : E) :
    fourth (fun y => T y y y) a b c d x = 0 := by
  change third (fun y => T y y y) b c d (x+a)-third (fun y => T y y y) b c d x = 0
  simp only [third_diag T h0 h1 h2,sub_self]

private def signedPointMix (z₀ : Circle) (p : Complement K)
    (U : Fin 3 → Matrix2) (F : Fin 3 → Fin 3 → Matrix2) : ℝ :=
  -(1/(4*Real.pi^2)) * (chartDensity (complementCoordinates K z₀ p))⁻¹ *
    (Matrix.trace (U 0*F 1 2)+Matrix.trace (U 1*F 2 0)+Matrix.trace (U 2*F 0 1)).re

private theorem signedPointMix_add0 (z₀ : Circle) (p : Complement K)
    (U V : Fin 3 → Matrix2) (F : Fin 3 → Fin 3 → Matrix2) :
    signedPointMix z₀ p (U+V) F = signedPointMix z₀ p U F+signedPointMix z₀ p V F := by
  simp only [signedPointMix,Pi.add_apply,add_mul,Matrix.trace_add,Complex.add_re]
  ring

private theorem signedPointMix_add1 (z₀ : Circle) (p : Complement K)
    (U : Fin 3 → Matrix2) (F G : Fin 3 → Fin 3 → Matrix2) :
    signedPointMix z₀ p U (F+G) = signedPointMix z₀ p U F+signedPointMix z₀ p U G := by
  simp only [signedPointMix,Pi.add_apply,mul_add,Matrix.trace_add,Complex.add_re]
  ring

private def nativeDensityL (A : SmoothConnection K) (z₀ : Circle) (p : Complement K)
    (a : ConeSmoothOneForm K HilbertSU2) : ℝ :=
  signedPointMix z₀ p (fun i => actualTimeLinear z₀ p i a)
    (fun i j => nativeSpatial0 A p (actualV K p z₀ i) (actualV K p z₀ j))

private def nativeDensityB (A : SmoothConnection K) (z₀ : Circle) (t : ℝ) (p : Complement K)
    (a b : ConeSmoothOneForm K HilbertSU2) : ℝ :=
  signedPointMix z₀ p (fun i => actualTimeLinear z₀ p i a)
    (fun i j => nativeSpatial1 A p t (actualV K p z₀ i) (actualV K p z₀ j) b)

private def nativeDensityT (z₀ : Circle) (t : ℝ) (p : Complement K)
    (a b c : ConeSmoothOneForm K HilbertSU2) : ℝ :=
  signedPointMix z₀ p (fun i => actualTimeLinear z₀ p i a)
    (fun i j => nativeSpatial2 p t (actualV K p z₀ i) (actualV K p z₀ j) b c)

private theorem nativeDensityL_add (A : SmoothConnection K) (z₀ : Circle) (p : Complement K)
    (a b : ConeSmoothOneForm K HilbertSU2) :
    nativeDensityL A z₀ p (a+b) = nativeDensityL A z₀ p a+nativeDensityL A z₀ p b := by
  unfold nativeDensityL
  rw [show (fun i => actualTimeLinear z₀ p i (a+b)) =
    (fun i => actualTimeLinear z₀ p i a)+(fun i => actualTimeLinear z₀ p i b) from
    funext (fun i => actualTimeLinear_add z₀ p i a b),signedPointMix_add0]

private theorem nativeDensityB_add0 (A : SmoothConnection K) (z₀ : Circle) (t : ℝ)
    (p : Complement K) (a b c : ConeSmoothOneForm K HilbertSU2) :
    nativeDensityB A z₀ t p (a+b) c = nativeDensityB A z₀ t p a c+nativeDensityB A z₀ t p b c := by
  unfold nativeDensityB
  rw [show (fun i => actualTimeLinear z₀ p i (a+b)) =
    (fun i => actualTimeLinear z₀ p i a)+(fun i => actualTimeLinear z₀ p i b) from
    funext (fun i => actualTimeLinear_add z₀ p i a b),signedPointMix_add0]

private theorem nativeDensityB_add1 (A : SmoothConnection K) (z₀ : Circle) (t : ℝ)
    (p : Complement K) (a b c : ConeSmoothOneForm K HilbertSU2) :
    nativeDensityB A z₀ t p a (b+c) = nativeDensityB A z₀ t p a b+nativeDensityB A z₀ t p a c := by
  unfold nativeDensityB
  rw [show (fun i j => nativeSpatial1 A p t (actualV K p z₀ i) (actualV K p z₀ j) (b+c)) =
    (fun i j => nativeSpatial1 A p t (actualV K p z₀ i) (actualV K p z₀ j) b)+
    (fun i j => nativeSpatial1 A p t (actualV K p z₀ i) (actualV K p z₀ j) c) from
    funext (fun i => funext (fun j => nativeSpatial1_add A p t (actualV K p z₀ i) (actualV K p z₀ j) b c)),
    signedPointMix_add1]

private theorem nativeDensityT_add0 (z₀ : Circle) (t : ℝ) (p : Complement K)
    (a b c d : ConeSmoothOneForm K HilbertSU2) :
    nativeDensityT z₀ t p (a+b) c d = nativeDensityT z₀ t p a c d+nativeDensityT z₀ t p b c d := by
  unfold nativeDensityT
  rw [show (fun i => actualTimeLinear z₀ p i (a+b)) =
    (fun i => actualTimeLinear z₀ p i a)+(fun i => actualTimeLinear z₀ p i b) from
    funext (fun i => actualTimeLinear_add z₀ p i a b),signedPointMix_add0]

private theorem nativeDensityT_add1 (z₀ : Circle) (t : ℝ) (p : Complement K)
    (a b c d : ConeSmoothOneForm K HilbertSU2) :
    nativeDensityT z₀ t p a (b+c) d = nativeDensityT z₀ t p a b d+nativeDensityT z₀ t p a c d := by
  unfold nativeDensityT
  rw [show (fun i j => nativeSpatial2 p t (actualV K p z₀ i) (actualV K p z₀ j) (b+c) d) =
    (fun i j => nativeSpatial2 p t (actualV K p z₀ i) (actualV K p z₀ j) b d)+
    (fun i j => nativeSpatial2 p t (actualV K p z₀ i) (actualV K p z₀ j) c d) from
    funext (fun i => funext (fun j => nativeSpatial2_add0 p t (actualV K p z₀ i) (actualV K p z₀ j) b c d)),
    signedPointMix_add1]

private theorem nativeDensityT_add2 (z₀ : Circle) (t : ℝ) (p : Complement K)
    (a b c d : ConeSmoothOneForm K HilbertSU2) :
    nativeDensityT z₀ t p a b (c+d) = nativeDensityT z₀ t p a b c+nativeDensityT z₀ t p a b d := by
  unfold nativeDensityT
  rw [show (fun i j => nativeSpatial2 p t (actualV K p z₀ i) (actualV K p z₀ j) b (c+d)) =
    (fun i j => nativeSpatial2 p t (actualV K p z₀ i) (actualV K p z₀ j) b c)+
    (fun i j => nativeSpatial2 p t (actualV K p z₀ i) (actualV K p z₀ j) b d) from
    funext (fun i => funext (fun j => nativeSpatial2_add1 p t (actualV K p z₀ i) (actualV K p z₀ j) b c d)),
    signedPointMix_add1]

private def rawSignedNativeDensity (A : SmoothConnection K) (z₀ : Circle) (t : ℝ)
    (p : Complement K) (a : ConeSmoothOneForm K HilbertSU2) : ℝ :=
  nativeDensityL A z₀ p a+nativeDensityB A z₀ t p a a+nativeDensityT z₀ t p a a a

private theorem rawSignedNativeDensity_fourth (A : SmoothConnection K) (z₀ : Circle) (t : ℝ)
    (p : Complement K) (x a b c d : ConeSmoothOneForm K HilbertSU2) :
    fourth (rawSignedNativeDensity A z₀ t p) a b c d x = 0 := by
  change fourth
    ((nativeDensityL A z₀ p + fun y => nativeDensityB A z₀ t p y y)+
       fun y => nativeDensityT z₀ t p y y y) a b c d x = 0
  simp only [fourth_add,
    fourth_additive _ (nativeDensityL_add A z₀ p),
    fourth_quadratic _ (nativeDensityB_add0 A z₀ t p) (nativeDensityB_add1 A z₀ t p),
    fourth_cubic _ (nativeDensityT_add0 z₀ t p) (nativeDensityT_add1 z₀ t p) (nativeDensityT_add2 z₀ t p),add_zero]

private theorem rawSignedNativeDensity_zero (A : SmoothConnection K) (z₀ : Circle) (t : ℝ)
    (p : Complement K) : rawSignedNativeDensity A z₀ t p 0 = 0 := by
  have hL := nativeDensityL_add A z₀ p 0 0
  have hB := nativeDensityB_add0 A z₀ t p 0 0 0
  have hT := nativeDensityT_add0 z₀ t p 0 0 0 0
  simp only [zero_add] at hL hB hT
  unfold rawSignedNativeDensity
  linarith

/-- Actual positive oriented density conversion, fixed native trace order
and Imori's minus sign. Both genuine pieces of the time-space tensor occur. -/
theorem actual_original_signed_cylinder_density_is_its_point_cubic
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ) (a : Core K n ell hn A k)
    (z₀ : Circle) (z : ℝ × Complement K) :
    -HonestLift.cylinderKappaDensity z₀ (affineNativeFamily K n ell hn A k a) z =
      rawSignedNativeDensity A z₀ z.1 z.2 a.val := by
  simp only [HonestLift.cylinderKappaDensity,orientedCoefficient,smul_eq_mul,
    actual_original_affine_temporal_curvature_is_its_linear_read,
    actual_original_affine_spatial_curvature_is_its_centered_quadratic_read,
    rawSignedNativeDensity,nativeDensityL,nativeDensityB,nativeDensityT,signedPointMix,
    mul_add,Matrix.trace_add,Complex.add_re]
  ring


/-- For the original signed native cylinder density on the fixed actual
oriented complement, the fourfold translation difference of its point
polynomial vanishes, with the same literal value for every actual core point. -/
theorem the_original_signed_strip_integrand_has_zero_fourth_variation :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (R : SmoothConnection K) (k : ℕ) (z₀ : Circle) (z : ℝ × Complement K),
  ∃ J : ConeSmoothOneForm K HilbertSU2 → ℝ,
    (∀ a : Core K ν ℓ hν R k,
      -HonestLift.cylinderKappaDensity z₀ (affineNativeFamily K ν ℓ hν R k a) z = J a.val) ∧
    J 0 = 0 ∧ ∀ x a b c d, fourth J a b c d x = 0 := by
  intro K ν ℓ hν R k z₀ z
  exact ⟨rawSignedNativeDensity R z₀ z.1 z.2,
    fun a => actual_original_signed_cylinder_density_is_its_point_cubic K ν ℓ hν R k a z₀ z,
    rawSignedNativeDensity_zero R z₀ z.1 z.2,
    rawSignedNativeDensity_fourth R z₀ z.1 z.2⟩

#print axioms the_original_signed_strip_integrand_has_zero_fourth_variation

example :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (R : SmoothConnection K) (k : ℕ) (z₀ : Circle) (z : ℝ × Complement K),
  ∃ J : ConeSmoothOneForm K HilbertSU2 → ℝ,
    (∀ a : Core K ν ℓ hν R k,
      -HonestLift.cylinderKappaDensity z₀ (affineNativeFamily K ν ℓ hν R k a) z = J a.val) ∧
    J 0 = 0 ∧ ∀ x a b c d, fourth J a b c d x = 0 :=
  the_original_signed_strip_integrand_has_zero_fourth_variation
end NativePointChart

section StripIntegration
open MeasureTheory
variable {E : Type*} [AddCommGroup E] {Z : Type*} [MeasurableSpace Z]

private theorem originalStrip_fourth_integral
    (μ : Measure Z) (g : E → Z → ℝ) (hg : ∀ x, Integrable (g x) μ)
    (hz : ∀ z x a b c d, fourth (fun y => g y z) a b c d x = 0)
    (x a b c d : E) : fourth (fun y => ∫ z, g y z ∂μ) a b c d x = 0 := by
  have I₁ (x h : E) : Integrable (fun z => delta h (fun y => g y z) x) μ :=
    (hg (x+h)).sub (hg x)
  have I₂ (x a b : E) : Integrable (fun z => second (fun y => g y z) a b x) μ :=
    (I₁ (x+a) b).sub (I₁ x b)
  have I₃ (x a b c : E) : Integrable (fun z => third (fun y => g y z) a b c x) μ :=
    (I₂ (x+a) b c).sub (I₂ x b c)
  let G (x : E) := ∫ z, g x z ∂μ
  have E₁ (x h : E) : delta h G x = ∫ z, delta h (fun y => g y z) x ∂μ :=
    (integral_sub (hg (x+h)) (hg x)).symm
  have E₂ (x a b : E) : second G a b x = ∫ z, second (fun y => g y z) a b x ∂μ := by
    change delta b G (x+a)-delta b G x = _
    rw [E₁,E₁]
    exact (integral_sub (I₁ (x+a) b) (I₁ x b)).symm
  have E₃ (x a b c : E) : third G a b c x = ∫ z, third (fun y => g y z) a b c x ∂μ := by
    change second G b c (x+a)-second G b c x = _
    rw [E₂,E₂]
    exact (integral_sub (I₂ (x+a) b c) (I₂ x b c)).symm
  change third G b c d (x+a)-third G b c d x = 0
  rw [E₃,E₃,← integral_sub (I₃ (x+a) b c d) (I₃ x b c d)]
  have he : (fun z => third (fun y => g y z) b c d (x+a)-
        third (fun y => g y z) b c d x) = (0 : Z → ℝ) := funext (fun z => hz z x a b c d)
  rw [he,integral_zero']

end StripIntegration

section ActualDenseChernSimons
open Filter Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.FullContracts20261013
open FloerPerturbations
open KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
open scoped Manifold Matrix Matrix.Norms.Elementwise

variable {K : Representative} {n ell : ℕ} {hn : (n : ℝ) ≠ 0}
  {A : SmoothConnection K} {k : ℕ}

/-- The raw carrier contains exactly original admissible smooth sections. -/
private def NativeCoreCarrier (h : CoreLinearityGoal K n ell hn A k) :
    Submodule ℝ (ConeSmoothOneForm K HilbertSU2) where
  carrier := Set.range (Subtype.val : Core K n ell hn A k → ConeSmoothOneForm K HilbertSU2)
  zero_mem' := h.1
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact h.2.1 a b
  smul_mem' := by
    rintro r _ ⟨a,rfl⟩
    exact h.2.2 r a

private def NativeCoreCarrier.asCore (h : CoreLinearityGoal K n ell hn A k)
    (a : NativeCoreCarrier h) : Core K n ell hn A k :=
  ⟨a.val,by
    obtain ⟨b,hb⟩ := a.property
    rw [← hb]
    exact b.property⟩

private def NativeCoreCarrier.fromCore (h : CoreLinearityGoal K n ell hn A k)
    (a : Core K n ell hn A k) : NativeCoreCarrier h := ⟨a.val,⟨a,rfl⟩⟩

private theorem sourceOneAsExtended_add (K : Representative) (a b : ConeSmoothOneForm K HilbertSU2) :
    oneAsExtended K (a+b) = oneAsExtended K a+oneAsExtended K b := by
  apply Prod.ext
  · simp [oneAsExtended]
  · rfl

private theorem actual_banach_core_add (a b c : Core K n ell hn A k)
    (hc : c.val = a.val+b.val) :
    coreToBanach K n ell hn A k c =
      coreToBanach K n ell hn A k a+coreToBanach K n ell hn A k b := by
  obtain ⟨_,hr⟩ := (actual_original_cover_and_physical_L2_preserve_sum_and_scale K n ell hn
    (oneAsExtended K a.val) (oneAsExtended K b.val) a.property.1 b.property.1 0).1
  have valueRead (u : SmoothExtended K)
      (he : u = oneAsExtended K a.val+oneAsExtended K b.val)
      (hu : OrbifoldSmooth K n ell u) :
      physicalValue K n ell hn u hu =
        physicalValue K n ell hn (oneAsExtended K a.val) a.property.1 +
          physicalValue K n ell hn (oneAsExtended K b.val) b.property.1 := by
    subst u
    exact hr
  have hret (j : Fin k) :
      oneJet K n hn A.val A.property.1 c.val (j.val+1) =
        oneJet K n hn A.val A.property.1 a.val (j.val+1) +
          oneJet K n hn A.val A.property.1 b.val (j.val+1) := by
    rw [hc]
    exact (actual_original_all_weighted_jet_rows_preserve_sum_and_scale K n hn A a.val b.val 0 (j.val+1)).1
  apply Subtype.ext
  change oneFormJetLpMap K n ell hn A.val A.property.1 k c =
    oneFormJetLpMap K n ell hn A.val A.property.1 k a+oneFormJetLpMap K n ell hn A.val A.property.1 k b
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact valueRead _ (by rw [hc,sourceOneAsExtended_add]) c.property.1
  · apply PiLp.ext
    intro j
    have ha := a.property.2 j
    have hb := b.property.2 j
    change (c.property.2 j).toLp (oneJet K n hn A.val A.property.1 c.val (j.val+1)) =
      ha.toLp _ + hb.toLp _
    rw [← MemLp.toLp_add ha hb]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.Eventually.of_forall (congrFun (hret j)))

private def actualBRead (h : CoreLinearityGoal K n ell hn A k) :
    NativeCoreCarrier h →+ BanachConfiguration K n ell hn A k := by
  let e (a : NativeCoreCarrier h) := coreToBanach K n ell hn A k (NativeCoreCarrier.asCore h a)
  have ha (a b : NativeCoreCarrier h) : e (a+b)=e a+e b :=
    actual_banach_core_add (NativeCoreCarrier.asCore h a) (NativeCoreCarrier.asCore h b)
      (NativeCoreCarrier.asCore h (a+b)) rfl
  have hz : e 0 = 0 := by
    have he := ha 0 0
    rw [zero_add] at he
    exact (add_left_cancel ((add_zero (e 0)).trans he)).symm
  exact { toFun := e, map_zero' := hz, map_add' := ha }

private theorem actualBRead_dense (hm : BanachModelComparisonGoal K n ell hn A k) :
    DenseRange (actualBRead hm.1) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image (Set.range (actualBRead hm.1))]
  have hRange : (Subtype.val '' Set.range (actualBRead hm.1)) =
      Set.range (oneFormJetLpMap K n ell hn A.val A.property.1 k) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨NativeCoreCarrier.asCore hm.1 a,rfl⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨actualBRead hm.1 (NativeCoreCarrier.fromCore hm.1 a),Set.mem_range_self _,rfl⟩
  rw [hRange,hm.2.1]
  exact x.property

private theorem actual_native_strip_fourth_range
    (hm : BanachModelComparisonGoal K n ell hn A k)
    (hcs : ChernSimonsRealizationGoal K n ell hn A k)
    (x a b c d : NativeCoreCarrier hm.1) :
    fourth (chernSimonsValue K n ell hn A k hcs) (actualBRead hm.1 a)
      (actualBRead hm.1 b) (actualBRead hm.1 c) (actualBRead hm.1 d) (actualBRead hm.1 x) = 0 := by
  let e := actualBRead hm.1
  let F := chernSimonsValue K n ell hn A k hcs
  let μ := (HonestLift.cylinderMeasure K).restrict (HonestLift.cylinderStrip K)
  let g (u : NativeCoreCarrier hm.1) (z : ℝ × Complement K) :=
    -HonestLift.cylinderKappaDensity (1 : Circle)
      (affineNativeFamily K n ell hn A k (NativeCoreCarrier.asCore hm.1 u)) z
  have hagree (u : NativeCoreCarrier hm.1) : F (e u) = 2 * (∫ z, g u z ∂μ) :=
    (Classical.choose_spec hcs.2.exists).2 (NativeCoreCarrier.asCore hm.1 u)
  have hg (u : NativeCoreCarrier hm.1) : Integrable (g u) μ :=
    hcs.1 (NativeCoreCarrier.asCore hm.1 u)
  have Hz (z : ℝ × Complement K) (u a b c d : NativeCoreCarrier hm.1) :
      fourth (fun y => g y z) a b c d u = 0 := by
    obtain ⟨J,hRead,_,hFour⟩ :=
      the_original_signed_strip_integrand_has_zero_fourth_variation K n ell hn A k (1 : Circle) z
    have e (y : NativeCoreCarrier hm.1) : g y z = J y.val :=
      hRead (NativeCoreCarrier.asCore hm.1 y)
    simp only [fourth,third,second,delta,e]
    exact hFour u.val a.val b.val c.val d.val
  have H := originalStrip_fourth_integral μ g hg Hz x a b c d
  change fourth F (e a) (e b) (e c) (e d) (e x) = 0
  have he (u v : NativeCoreCarrier hm.1) : e u + e v = e (u+v) := (e.map_add u v).symm
  simp only [fourth,third,second,delta,he,hagree]
  unfold fourth third second delta at H
  linarith only [H]

private theorem actual_value_fourth_and_zero
    (hcs : ChernSimonsRealizationGoal K n ell hn A k) :
    let F := chernSimonsValue K n ell hn A k hcs
    Continuous F ∧ F 0 = 0 ∧
      (∀ x a b c d, fourth F a b c d x = 0) := by
  let hm := the_original_boundary_sobolev_completion_is_its_actual_banach_model K n ell hn A k
  let e := actualBRead hm.1
  let F := chernSimonsValue K n ell hn A k hcs
  have hF : Continuous F := (Classical.choose_spec hcs.2.exists).1
  refine ⟨hF,?_,?_⟩
  · let u : NativeCoreCarrier hm.1 := 0
    have hagree : F (e u) = coreChernSimons K n ell hn A k (NativeCoreCarrier.asCore hm.1 u) :=
      (Classical.choose_spec hcs.2.exists).2 (NativeCoreCarrier.asCore hm.1 u)
    have hzero : e u = 0 := e.map_zero
    change F 0 = 0
    rw [← hzero,hagree,coreChernSimons,HonestLift.imoriCSIncrement]
    have hread : (fun z => -HonestLift.cylinderKappaDensity (1 : Circle)
        (affineNativeFamily K n ell hn A k (NativeCoreCarrier.asCore hm.1 u)) z) = 0 := by
      funext z
      obtain ⟨J,hRead,hZero,_⟩ :=
        the_original_signed_strip_integrand_has_zero_fourth_variation K n ell hn A k (1 : Circle) z
      exact (hRead (NativeCoreCarrier.asCore hm.1 u)).trans hZero
    rw [hread,integral_zero',mul_zero]
  · let φ (v : BanachConfiguration K n ell hn A k × BanachConfiguration K n ell hn A k ×
        BanachConfiguration K n ell hn A k × BanachConfiguration K n ell hn A k ×
          BanachConfiguration K n ell hn A k) :=
        fourth F v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 v.1
    have hc : Continuous φ := by
      dsimp only [φ,fourth,third,second,delta]
      fun_prop
    have h := actualBRead_dense hm
    have hd := h.prodMap (h.prodMap (h.prodMap (h.prodMap h)))
    have hg := isClosed_property hd (p := fun v => φ v = 0)
      (isClosed_eq hc continuous_const)
    intro x a b c d
    apply hg _ (x,a,b,c,d)
    rintro ⟨x',a',b',c',d'⟩
    exact actual_native_strip_fourth_range hm hcs x' a' b' c' d'


/-- The zero and fourth-difference identities move from the same core into the
actual Banach domain with no separate coefficient-integrability requirement. -/
theorem the_actual_realized_cs_has_zero_fourth_difference_on_its_completed_domain :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (A : SmoothConnection K) (m : ℕ) (hcs : ChernSimonsRealizationGoal K ν ℓ hν A m),
  let F := chernSimonsValue K ν ℓ hν A m hcs
  Continuous F ∧ F 0 = 0 ∧ ∀ x a b c d, fourth F a b c d x = 0 := by
  intro K ν ℓ hν A m hcs
  exact actual_value_fourth_and_zero hcs

#print axioms the_actual_realized_cs_has_zero_fourth_difference_on_its_completed_domain

example :
∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (A : SmoothConnection K) (m : ℕ) (hcs : ChernSimonsRealizationGoal K ν ℓ hν A m),
  let F := chernSimonsValue K ν ℓ hν A m hcs
  Continuous F ∧ F 0 = 0 ∧ ∀ x a b c d, fourth F a b c d x = 0 :=
  the_actual_realized_cs_has_zero_fourth_difference_on_its_completed_domain

end ActualDenseChernSimons
section ContinuousReal
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_additive_real_homogeneity
    (f : E → ℝ) (hf : Continuous f) (ha : ∀ u v, f (u+v) = f u+f v) :
    ∀ (r : ℝ) x, f (r • x) = r • f x := by
  have h₀ : f 0 = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    linarith
  let L : E →+ ℝ := { toFun := f, map_zero' := h₀, map_add' := ha }
  intro r x
  apply isClosed_property (Rat.denseRange_cast (𝕜 := ℝ)) _ _ r
  · exact isClosed_eq (hf.comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const)
  · intro q
    change L ((q : ℝ) • x) = (q : ℝ) • L x
    exact map_ratCast_smul L ℝ ℝ q x


private theorem cont_delta2 (f : E → ℝ) (hf : Continuous f) :
    Continuous fun v : Fin 2 → E => second f (v 0) (v 1) 0 := by
  simp only [second,delta]
  fun_prop

private theorem cont_delta3 (f : E → ℝ) (hf : Continuous f) :
    Continuous fun v : Fin 3 → E => third f (v 0) (v 1) (v 2) 0 := by
  simp only [third,second,delta]
  fun_prop

/-- Continuous scalar functions with genuinely zero fourth mixed shift difference
are the sum of continuous homogeneous polynomial terms of orders zero to three. -/
theorem actual_continuous_scalar_fourth_difference_zero_gives_cubic
    (f : E → ℝ) (hf : Continuous f) (h4 : ∀ x a b c d, fourth f a b c d x = 0) :
    ∃ (L : E →L[ℝ] ℝ) (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ)
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ),
      (∀ x, f x = f 0+L x+B ![x,x]+T ![x,x,x]) ∧
      (∀ a b, B ![a,b] = B ![b,a]) ∧
      (∀ a b c, T ![a,b,c] = T ![b,a,c] ∧ T ![a,b,c] = T ![a,c,b]) ∧
      ContDiff ℝ ∞ f := by
  classical
  let A (a b c : E) := third f a b c 0 / 6
  have A0 (a a' b c : E) : A (a+a') b c = A a b c+A a' b c := by
    simp only [A,third_add0 h4,add_div]
  have A1 (a b b' c : E) : A a (b+b') c = A a b c+A a b' c := by
    simp only [A,third_add1 h4,add_div]
  have A2 (a b c c' : E) : A a b (c+c') = A a b c+A a b c' := by
    simp only [A,third_add2 h4,add_div]
  have P01 (a b c : E) : A a b c = A b a c := congrArg (fun r : ℝ => r / 6) (third_swap01 f a b c 0)
  have P12 (a b c : E) : A a b c = A a c b := congrArg (fun r : ℝ => r / 6) (third_swap12 f a b c 0)
  have Ac : Continuous (fun v : Fin 3 → E => A (v 0) (v 1) (v 2)) :=
    (cont_delta3 f hf).div_const _
  have Ac0 (b c : E) : Continuous (fun a => A a b c) := by
    dsimp only [A,third,second,delta]
    fun_prop
  have Ac1 (a c : E) : Continuous (fun b => A a b c) := by
    dsimp only [A,third,second,delta]
    fun_prop
  have Ac2 (a b : E) : Continuous (fun c => A a b c) := by
    dsimp only [A,third,second,delta]
    fun_prop
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ :=
    { toFun := fun v => A (v 0) (v 1) (v 2)
      map_update_add' := by
        intro _ v i u w
        have h01 : (0 : Fin 3) ≠ 1 := by omega
        have h02 : (0 : Fin 3) ≠ 2 := by omega
        have h10 : (1 : Fin 3) ≠ 0 := by omega
        have h12 : (1 : Fin 3) ≠ 2 := by omega
        have h20 : (2 : Fin 3) ≠ 0 := by omega
        have h21 : (2 : Fin 3) ≠ 1 := by omega
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h02,Function.update_of_ne h10,Function.update_of_ne h12,Function.update_of_ne h20,Function.update_of_ne h21] using A0 u w (v 1) (v 2)
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h02,Function.update_of_ne h10,Function.update_of_ne h12,Function.update_of_ne h20,Function.update_of_ne h21] using A1 (v 0) u w (v 2)
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h02,Function.update_of_ne h10,Function.update_of_ne h12,Function.update_of_ne h20,Function.update_of_ne h21] using A2 (v 0) (v 1) u w
      map_update_smul' := by
        intro _ v i t u
        have h01 : (0 : Fin 3) ≠ 1 := by omega
        have h02 : (0 : Fin 3) ≠ 2 := by omega
        have h10 : (1 : Fin 3) ≠ 0 := by omega
        have h12 : (1 : Fin 3) ≠ 2 := by omega
        have h20 : (2 : Fin 3) ≠ 0 := by omega
        have h21 : (2 : Fin 3) ≠ 1 := by omega
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h02,Function.update_of_ne h10,Function.update_of_ne h12,Function.update_of_ne h20,Function.update_of_ne h21] using continuous_additive_real_homogeneity (fun a => A a (v 1) (v 2))
            (Ac0 (v 1) (v 2)) (fun a b => A0 a b (v 1) (v 2)) t u
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h02,Function.update_of_ne h10,Function.update_of_ne h12,Function.update_of_ne h20,Function.update_of_ne h21] using continuous_additive_real_homogeneity (fun b => A (v 0) b (v 2))
            (Ac1 (v 0) (v 2)) (fun a b => A1 (v 0) a b (v 2)) t u
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h02,Function.update_of_ne h10,Function.update_of_ne h12,Function.update_of_ne h20,Function.update_of_ne h21] using continuous_additive_real_homogeneity (fun c => A (v 0) (v 1) c)
            (Ac2 (v 0) (v 1)) (fun a b => A2 (v 0) (v 1) a b) t u
      cont := Ac }
  have Tread (a b c : E) : T ![a,b,c] = A a b c := rfl
  have Tcont : Continuous (fun x : E => A x x x) := by
    dsimp only [A,third,second,delta]
    fun_prop
  let f₂ : E → ℝ := f-(fun x => A x x x)
  have hf₂ : Continuous f₂ := hf.sub Tcont
  have h3 : ∀ x a b c, third f₂ a b c x = 0 := by
    intro x a b c
    change third (f-(fun u => A u u u)) a b c x = 0
    rw [third_sub,third_base_independent h4 a b c x,third_diag A A0 A1 A2]
    have e1 : A a c b = A a b c := P12 a c b
    have e2 : A b a c = A a b c := P01 b a c
    have e3 : A b c a = A a b c := (P12 b c a).trans e2
    have e4 : A c a b = A a b c := (P01 c a b).trans e1
    have e5 : A c b a = A a b c := (P01 c b a).trans e3
    rw [e1,e2,e3,e4,e5]
    dsimp only [A]
    ring
  let D (a b : E) := second f₂ a b 0 / 2
  have D0 (a a' b : E) : D (a+a') b = D a b+D a' b := by
    simp only [D,second_add0 h3,add_div]
  have D1 (a b b' : E) : D a (b+b') = D a b+D a b' := by
    simp only [D,second_add1 h3,add_div]
  have Dswap (a b : E) : D a b = D b a := congrArg (fun r : ℝ => r / 2) (second_swap f₂ a b 0)
  have Dc : Continuous (fun v : Fin 2 → E => D (v 0) (v 1)) :=
    (cont_delta2 f₂ hf₂).div_const _
  have Dc0 (b : E) : Continuous (fun a => D a b) := by
    dsimp only [D,second,delta]
    fun_prop
  have Dc1 (a : E) : Continuous (fun b => D a b) := by
    dsimp only [D,second,delta]
    fun_prop
  let B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
    { toFun := fun v => D (v 0) (v 1)
      map_update_add' := by
        intro _ v i u w
        have h01 : (0 : Fin 2) ≠ 1 := by omega
        have h10 : (1 : Fin 2) ≠ 0 := by omega
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h10] using D0 u w (v 1)
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h10] using D1 (v 0) u w
      map_update_smul' := by
        intro _ v i t u
        have h01 : (0 : Fin 2) ≠ 1 := by omega
        have h10 : (1 : Fin 2) ≠ 0 := by omega
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h10] using continuous_additive_real_homogeneity (fun a => D a (v 1))
            (Dc0 (v 1)) (fun a b => D0 a b (v 1)) t u
        · simpa only [Function.update_self,Function.update_of_ne h01,Function.update_of_ne h10] using continuous_additive_real_homogeneity (fun b => D (v 0) b)
            (Dc1 (v 0)) (fun a b => D1 (v 0) a b) t u
      cont := Dc }
  have Bread (a b : E) : B ![a,b] = D a b := rfl
  have Bcont : Continuous (fun x : E => D x x) := by
    dsimp only [D,second,delta]
    fun_prop
  let f₁ : E → ℝ := f₂-(fun x => D x x)
  have hf₁ : Continuous f₁ := hf₂.sub Bcont
  have h2 : ∀ x a b, second f₁ a b x = 0 := by
    intro x a b
    change second (f₂-(fun u => D u u)) a b x = 0
    rw [second_sub,second_base_independent h3 a b x,second_diag D D0 D1,Dswap b a]
    dsimp only [D]
    ring
  let Lf (x : E) := delta x f₁ 0
  have Ladd (u v : E) : Lf (u+v) = Lf u+Lf v := delta_step_additive h2 u v 0
  have Lcont : Continuous Lf := by
    change Continuous (fun x : E => f₁ (0+x)-f₁ 0)
    fun_prop
  let L : E →L[ℝ] ℝ :=
    { toFun := Lf, map_add' := Ladd,
      map_smul' := continuous_additive_real_homogeneity Lf Lcont Ladd, cont := Lcont }
  have AZero : A 0 0 0 = 0 := by
    have e := A0 0 0 0 0
    rw [zero_add] at e
    linarith
  have DZero : D 0 0 = 0 := by
    have e := D0 0 0 0
    rw [zero_add] at e
    linarith
  have hEq (x : E) : f x = f 0+L x+B ![x,x]+T ![x,x,x] := by
    rw [Bread,Tread]
    change f x = f 0+delta x f₁ 0+D x x+A x x x
    simp only [delta,zero_add,f₁,f₂,Pi.sub_apply,AZero,DZero]
    ring
  refine ⟨L,B,T,hEq,?_,?_,?_⟩
  · intro a b
    simpa only [Bread] using Dswap a b
  · intro a b c
    simpa only [Tread] using And.intro (P01 a b c) (P12 a b c)
  · have hB : ContDiff ℝ ∞ (fun x : E => (![x,x] : Fin 2 → E)) := by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> exact (contDiff_id : ContDiff ℝ ∞ (id : E → E))
    have hT : ContDiff ℝ ∞ (fun x : E => (![x,x,x] : Fin 3 → E)) := by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> exact (contDiff_id : ContDiff ℝ ∞ (id : E → E))
    have h : ContDiff ℝ ∞ (fun x : E => f 0+L x+B ![x,x]+T ![x,x,x]) :=
      ((contDiff_const.add L.contDiff).add (B.contDiff.comp hB)).add (T.contDiff.comp hT)
    have he : f = (fun x : E => f 0+L x+B ![x,x]+T ![x,x,x]) := funext hEq
    rwa [← he] at h

#print axioms actual_continuous_scalar_fourth_difference_zero_gives_cubic
example :
  ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (F : U → ℝ), Continuous F →
    (∀ x h₀ h₁ h₂ h₃, fourth F h₀ h₁ h₂ h₃ x = 0) →
    ∃ (D : U →L[ℝ] ℝ)
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => U) ℝ)
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => U) ℝ),
      (∀ x, F x = F 0+D x+Q ![x,x]+T ![x,x,x]) ∧
      (∀ a b, Q ![a,b] = Q ![b,a]) ∧
      (∀ a b c, T ![a,b,c] = T ![b,a,c] ∧ T ![a,b,c] = T ![a,c,b]) ∧
      ContDiff ℝ ∞ F :=
  actual_continuous_scalar_fourth_difference_zero_gives_cubic

end ContinuousReal


/-- The last zero-value and derivative conversion is alphabetical in the
Banach type, so the native proof does not unfold its weighted jet subtype. -/
private theorem completed_zero_based_polynomial_from_fourth {U : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (F : U → ℝ)
    (h : Continuous F ∧ F 0 = 0 ∧ ∀ x a b c d, fourth F a b c d x = 0) :
    F 0 = 0 ∧
      (∃ (L : U →L[ℝ] ℝ) (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => U) ℝ)
         (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => U) ℝ),
       (∀ x, F x = L x+B ![x,x]+T ![x,x,x]) ∧
       (∀ a b, B ![a,b] = B ![b,a]) ∧
       (∀ a b c, T ![a,b,c] = T ![b,a,c] ∧ T ![a,b,c] = T ![a,c,b])) ∧
      ContDiff ℝ ∞ F ∧ ∀ x, HasFDerivAt F (fderiv ℝ F x) x := by
  obtain ⟨hf,h0,h4⟩ := h
  obtain ⟨L,B,T,hread,hB,hT,hSmooth⟩ :=
    actual_continuous_scalar_fourth_difference_zero_gives_cubic F hf h4
  refine ⟨h0,⟨L,B,T,?_,hB,hT⟩,hSmooth,?_⟩
  · intro x
    have he := hread x
    rw [h0,zero_add] at he
    exact he
  · intro x
    exact (hSmooth.differentiable (by simp) x).hasFDerivAt


section OriginalFullConclusion
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts

/-- The actually realized original, metric-normalized Chern–Simons functional
on the original Banach configuration is cubic, without assuming any derivative. -/
theorem the_original_realized_chern_simons_is_its_smooth_banach_cubic :
∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : SmoothConnection K) (k : ℕ) (hcs : ChernSimonsRealizationGoal K n ell hn A k),
  let U := BanachConfiguration K n ell hn A k
  let F := chernSimonsValue K n ell hn A k hcs
  F 0 = 0 ∧
    (∃ (L : U →L[ℝ] ℝ) (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => U) ℝ)
        (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => U) ℝ),
      (∀ x, F x = L x+B ![x,x]+T ![x,x,x]) ∧
      (∀ a b, B ![a,b] = B ![b,a]) ∧
      (∀ a b c, T ![a,b,c] = T ![b,a,c] ∧ T ![a,b,c] = T ![a,c,b])) ∧
    ContDiff ℝ ∞ F ∧ ∀ x, HasFDerivAt F (fderiv ℝ F x) x := by
  intro K n ell hn A k hcs
  exact completed_zero_based_polynomial_from_fourth
    (chernSimonsValue K n ell hn A k hcs) (actual_value_fourth_and_zero hcs)

#print axioms the_original_realized_chern_simons_is_its_smooth_banach_cubic

example :
∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : SmoothConnection K) (k : ℕ) (hcs : ChernSimonsRealizationGoal K n ell hn A k),
  let U := BanachConfiguration K n ell hn A k
  let F := chernSimonsValue K n ell hn A k hcs
  F 0 = 0 ∧
    (∃ (L : U →L[ℝ] ℝ) (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => U) ℝ)
        (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => U) ℝ),
      (∀ x, F x = L x+B ![x,x]+T ![x,x,x]) ∧
      (∀ a b, B ![a,b] = B ![b,a]) ∧
      (∀ a b c, T ![a,b,c] = T ![b,a,c] ∧ T ![a,b,c] = T ![a,c,b])) ∧
    ContDiff ℝ ∞ F ∧ ∀ x, HasFDerivAt F (fderiv ℝ F x) x :=
  the_original_realized_chern_simons_is_its_smooth_banach_cubic

end OriginalFullConclusion
end KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic
