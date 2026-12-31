import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageCoorientation
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Sign.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! M549 SOURCE ONLY. One FULL original-P M534 producer is retained unchanged;
only SAME-A positive smooth subatlas output is appended. The ambient basis is
literally transported by original arbitrary e, never replaced or sign-flipped.
M543 final SOURCE_STOP private bodies follow verbatim in this same file.
Actual strict M534 parent exists; Root gate/registration remains required.
Native/import/printer/probe0 in this author scope. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u v a
open Set Function Module IsManifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Unknotting KnotHolonomy.Geometry SurfaceLocalGeometry

/- BEGIN exact M543 final private namespace bodies -/
namespace M543FiberLinear

variable {V : Type v} {A : Type a}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup A] [Module ℝ A]

private def normalFrame (std : Basis (Fin 3) ℝ V) (n : A) (L : V →ₗ[ℝ] A) :
    Fin 4 → A := Fin.cons n (fun j => L (std j))

private def frameDet (ambient : Basis (Fin 4) ℝ A)
    (std : Basis (Fin 3) ℝ V) (n : A) (L : V →ₗ[ℝ] A) : ℝ :=
  ambient.det (normalFrame std n L)

private lemma positive_normal_covector_ne_zero (a : A →ₗ[ℝ] ℝ) (n : A)
    (hn : 0 < a n) : a ≠ 0 := by
  intro ha
  have hz : a n = 0 := by rw [ha, LinearMap.zero_apply]
  exact (ne_of_gt hn) hz

private lemma normalFrame_linearIndependent (std : Basis (Fin 3) ℝ V)
    (L : V →ₗ[ℝ] A) (a : A →ₗ[ℝ] ℝ) (n : A)
    (hL : Injective L) (hcomp : a.comp L = 0) (hn : 0 < a n) :
    LinearIndependent ℝ (normalFrame std n L) := by
  have hLK : LinearMap.range L ≤ LinearMap.ker a :=
    LinearMap.range_le_ker_iff.mpr hcomp
  have hv : LinearIndependent ℝ (fun j : Fin 3 => L (std j)) := by
    simpa only [Function.comp_def] using
      std.linearIndependent.map' L (LinearMap.ker_eq_bot_of_injective hL)
  have hs : Submodule.span ℝ (Set.range (fun j : Fin 3 => L (std j))) ≤
      LinearMap.ker a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hLK ⟨std j, rfl⟩
  have hnspan : n ∉ Submodule.span ℝ (Set.range (fun j : Fin 3 => L (std j))) := by
    intro hm
    exact (ne_of_gt hn) (LinearMap.mem_ker.mp (hs hm))
  exact hv.finCons hnspan

private lemma normalFrame_span (ambient : Basis (Fin 4) ℝ A)
    (std : Basis (Fin 3) ℝ V) (n : A) (L : V →ₗ[ℝ] A)
    (hli : LinearIndependent ℝ (normalFrame std n L)) :
    Submodule.span ℝ (Set.range (normalFrame std n L)) = ⊤ := by
  apply hli.span_eq_top_of_card_eq_finrank
  exact (Module.finrank_eq_card_basis ambient).symm

private theorem frameDet_ne_zero (ambient : Basis (Fin 4) ℝ A)
    (std : Basis (Fin 3) ℝ V) (L : V →ₗ[ℝ] A) (a : A →ₗ[ℝ] ℝ) (n : A)
    (hL : Injective L) (hcomp : a.comp L = 0) (hn : 0 < a n) :
    frameDet ambient std n L ≠ 0 := by
  have hli := normalFrame_linearIndependent std L a n hL hcomp hn
  have hsp := normalFrame_span ambient std n L hli
  exact ((ambient.is_basis_iff_det).mp ⟨hli, hsp⟩).ne_zero

private theorem normal_replacement_formula (ambient : Basis (Fin 4) ℝ A)
    (std : Basis (Fin 3) ℝ V) (L : V →ₗ[ℝ] A) (a : A →ₗ[ℝ] ℝ)
    (n n' : A) (hL : Injective L) (hcomp : a.comp L = 0) (hn : 0 < a n) :
    frameDet ambient std n' L = (a n' / a n) * frameDet ambient std n L := by
  classical
  have hli := normalFrame_linearIndependent std L a n hL hcomp hn
  have hsp := normalFrame_span ambient std n L hli
  let B : Basis (Fin 4) ℝ A := Basis.mk hli hsp.ge
  have hB : (B : Fin 4 → A) = normalFrame std n L := Basis.coe_mk ..
  have hB0 : B 0 = n := by simpa [normalFrame] using congrFun hB 0
  have hBs (j : Fin 3) : B j.succ = L (std j) := by
    simpa [normalFrame] using congrFun hB j.succ
  have hcov : a = (a n) • B.coord 0 := by
    apply B.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Basis.coord_apply] using congrArg a hB0
    · have hz : a (B j.succ) = 0 := by
        rw [hBs]
        exact congrArg (fun f : V →ₗ[ℝ] ℝ => f (std j)) hcomp
      simpa [Basis.coord_apply] using hz
  have hac : a n' = a n * B.coord 0 n' := by
    change a n' = ((a n) • B.coord 0) n'
    exact congrArg (fun f : A →ₗ[ℝ] ℝ => f n') hcov
  have hc : B.coord 0 n' = a n' / a n := by
    apply (eq_div_iff (ne_of_gt hn)).2
    rw [hac]
    exact mul_comm _ _
  have hu : Function.update (normalFrame std n L) 0 n' = normalFrame std n' L := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [normalFrame]
  have hd : frameDet ambient std n L * B.coord 0 n' = frameDet ambient std n' L := by
    have h := congrArg (fun f : A →ₗ[ℝ] ℝ => f n')
      (ambient.det_smul_mk_coord_eq_det_update hli hsp.ge 0)
    change frameDet ambient std n L * B.coord 0 n' =
      ambient.det (Function.update (normalFrame std n L) 0 n') at h
    simpa only [hu, frameDet] using h
  rw [← hd, hc]
  exact mul_comm _ _

private theorem positive_normal_same_sign (ambient : Basis (Fin 4) ℝ A)
    (std : Basis (Fin 3) ℝ V) (L : V →ₗ[ℝ] A) (a : A →ₗ[ℝ] ℝ)
    (n n' : A) (hL : Injective L) (hcomp : a.comp L = 0)
    (hn : 0 < a n) (hn' : 0 < a n') :
    SignType.sign (frameDet ambient std n' L) =
      SignType.sign (frameDet ambient std n L) ∧
    0 < frameDet ambient std n' L / frameDet ambient std n L := by
  have hc : 0 < a n' / a n := div_pos hn' hn
  have hd := normal_replacement_formula ambient std L a n n' hL hcomp hn
  have hnonzero := frameDet_ne_zero ambient std L a n hL hcomp hn
  constructor
  · rw [hd, _root_.sign_mul, sign_pos hc, one_mul]
  · have hr : frameDet ambient std n' L / frameDet ambient std n L = a n' / a n := by
      apply (div_eq_iff hnonzero).2
      exact hd
    rw [hr]
    exact hc

private theorem tangent_transition_formula (ambient : Basis (Fin 4) ℝ A)
    (std : Basis (Fin 3) ℝ V) (n : A) (L : V →ₗ[ℝ] A) (T : V →ₗ[ℝ] V) :
    frameDet ambient std n (L.comp T) =
      frameDet ambient std n L * LinearMap.det T := by
  let omega : V [⋀^Fin 3]→ₗ[ℝ] ℝ := (ambient.det.curryLeft n).compLinearMap L
  have h := AlternatingMap.congr_fun (omega.eq_smul_basis_det std) (T ∘ std)
  change omega (T ∘ std) = omega std * LinearMap.det T
  simpa only [AlternatingMap.smul_apply, Basis.det_comp, Basis.det_self,
    mul_one, smul_eq_mul] using h

private theorem cooriented_transition_determinant (ambient : Basis (Fin 4) ℝ A)
    (std : Basis (Fin 3) ℝ V) (Le Ld : V →ₗ[ℝ] A)
    (ae ad : A →ₗ[ℝ] ℝ) (ne nd : A) (T : V →ₗ[ℝ] V) (lambda : ℝ)
    (hLe : Injective Le) (hLd : Injective Ld)
    (hecomp : ae.comp Le = 0) (hdcomp : ad.comp Ld = 0)
    (hco : ae = lambda • ad) (hlambda : 0 < lambda)
    (hne : 0 < ae ne) (hnd : 0 < ad nd) (hT : Le = Ld.comp T) :
    let de := frameDet ambient std ne Le
    let dd := frameDet ambient std nd Ld
    ae ≠ 0 ∧ ad ≠ 0 ∧ de ≠ 0 ∧ dd ≠ 0 ∧ LinearMap.det T ≠ 0 ∧
    ∃ c : ℝ, 0 < c ∧ de = c * LinearMap.det T * dd ∧
      de / dd = c * LinearMap.det T ∧
      SignType.sign (de / dd) = SignType.sign (LinearMap.det T) ∧
      ((0 < de ∧ 0 < dd) → 0 < LinearMap.det T) := by
  let de := frameDet ambient std ne Le
  let dd := frameDet ambient std nd Ld
  have hde : de ≠ 0 := frameDet_ne_zero ambient std Le ae ne hLe hecomp hne
  have hdd : dd ≠ 0 := frameDet_ne_zero ambient std Ld ad nd hLd hdcomp hnd
  have hneD : 0 < ad ne := by
    have hpos : 0 < lambda * ad ne := by
      rw [hco] at hne
      simpa only [LinearMap.smul_apply, smul_eq_mul] using hne
    nlinarith
  let c : ℝ := ad ne / ad nd
  have hc : 0 < c := div_pos hneD hnd
  have hfactor : de = c * LinearMap.det T * dd := by
    calc
      de = frameDet ambient std ne (Ld.comp T) := by rw [← hT]
      _ = frameDet ambient std ne Ld * LinearMap.det T :=
        tangent_transition_formula ambient std ne Ld T
      _ = c * LinearMap.det T * dd := by
        rw [normal_replacement_formula ambient std Ld ad nd ne hLd hdcomp hnd]
        dsimp only [c, dd]
        ring
  have hdet : LinearMap.det T ≠ 0 := by
    intro hz
    apply hde
    simpa only [hz, mul_zero, zero_mul] using hfactor
  have hratio : de / dd = c * LinearMap.det T := by
    exact (div_eq_iff hdd).2 hfactor
  have hsign : SignType.sign (de / dd) = SignType.sign (LinearMap.det T) := by
    rw [hratio, _root_.sign_mul, sign_pos hc, one_mul]
  have hpositive : (0 < de ∧ 0 < dd) → 0 < LinearMap.det T := by
    rintro ⟨he, hd⟩
    have hr : 0 < c * LinearMap.det T := by rw [← hratio]; exact div_pos he hd
    nlinarith
  exact ⟨positive_normal_covector_ne_zero ae ne hne,
    positive_normal_covector_ne_zero ad nd hnd, hde, hdd, hdet,
    c, hc, hfactor, hratio, hsign, hpositive⟩

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private def euclideanStd3 : Basis (Fin 3) ℝ E3 := PiLp.basisFun 2 ℝ (Fin 3)

private lemma euclideanStd3_apply (j : Fin 3) :
    euclideanStd3 j = EuclideanSpace.single j (1 : ℝ) := by
  simpa only [euclideanStd3, EuclideanSpace.single] using PiLp.basisFun_apply (p := 2) (𝕜 := ℝ) (ι := Fin 3) j

/- The actual chart derivative API uses continuous linear maps on Euclidean E3.
The supplied ambient basis is unchanged; all equalities below are exact forgetful images.
-/
private theorem euclidean_continuous_transition {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ambient : Basis (Fin 4) ℝ E) (Le Ld : E3 →L[ℝ] E)
    (ae ad : E →L[ℝ] ℝ) (ne nd : E) (T : E3 →L[ℝ] E3) (lambda : ℝ)
    (hLe : Injective Le) (hLd : Injective Ld)
    (hecomp : ae.comp Le = 0) (hdcomp : ad.comp Ld = 0)
    (hco : ae = lambda • ad) (hlambda : 0 < lambda)
    (hne : 0 < ae ne) (hnd : 0 < ad nd) (hT : Le = Ld.comp T) :
    let de := frameDet ambient euclideanStd3 ne Le.toLinearMap
    let dd := frameDet ambient euclideanStd3 nd Ld.toLinearMap
    de ≠ 0 ∧ dd ≠ 0 ∧
      SignType.sign (de / dd) = SignType.sign (LinearMap.det T.toLinearMap) ∧
      ((0 < de ∧ 0 < dd) → 0 < LinearMap.det T.toLinearMap) := by
  have heLin : ae.toLinearMap.comp Le.toLinearMap = 0 :=
    congrArg (fun f : E3 →L[ℝ] ℝ => f.toLinearMap) hecomp
  have hdLin : ad.toLinearMap.comp Ld.toLinearMap = 0 :=
    congrArg (fun f : E3 →L[ℝ] ℝ => f.toLinearMap) hdcomp
  have hcoLin : ae.toLinearMap = lambda • ad.toLinearMap :=
    congrArg (fun f : E →L[ℝ] ℝ => f.toLinearMap) hco
  have hTLin : Le.toLinearMap = Ld.toLinearMap.comp T.toLinearMap :=
    congrArg (fun f : E3 →L[ℝ] E => f.toLinearMap) hT
  have h := cooriented_transition_determinant ambient euclideanStd3
    Le.toLinearMap Ld.toLinearMap ae.toLinearMap ad.toLinearMap ne nd T.toLinearMap lambda
    hLe hLd heLin hdLin hcoLin hlambda hne hnd hTLin
  rcases h with ⟨_, _, hde, hdd, _, c, hc, hfactor, hratio, hsign, hpositive⟩
  exact ⟨hde, hdd, hsign, hpositive⟩
private theorem positive_normal_exists (a : A →ₗ[ℝ] ℝ) (ha : a ≠ 0) :
    ∃ n : A, 0 < a n := by
  have hex : ∃ x : A, a x ≠ 0 := by
    by_contra h
    apply ha
    ext x
    by_contra hx
    exact h ⟨x,hx⟩
  obtain ⟨x,hx⟩ := hex
  refine ⟨a x • x,?_⟩
  simpa only [map_smul,smul_eq_mul] using (mul_self_pos.mpr hx)

end M543FiberLinear

/- M543 source-only narrow helper candidate. Uncompiled.
   Inherit the actual imports; no import change is proposed.
   Source H3 and target E4 are their model spaces throughout the raw continuity lemma.
   No ordinary derivative of a clamped model inverse is used. -/
open Set Function IsManifold
open scoped Manifold ContDiff Topology

namespace M543ModelDerivativeCandidate

variable {E3 : Type*} [NormedAddCommGroup E3] [NormedSpace Real E3]
variable {H3 : Type*} [TopologicalSpace H3]
variable {E4 : Type*} [NormedAddCommGroup E4] [NormedSpace Real E4]
variable {I3 : ModelWithCorners Real E3 H3}
variable {I4 : ModelWithCorners Real E4 E4}

set_option backward.isDefEq.respectTransparency false in
/-- Raw manifold derivatives vary continuously between actual model spaces.
The set is open in H3, so it may contain the actual boundary radial coordinate zero. -/
private theorem continuousOn_model_mfderiv
    {f : H3 -> E4} {s : Set H3} (hs : IsOpen s)
    (hf : ContMDiffOn I3 I4 ∞ f s) :
    ContinuousOn (show H3 → E3 →L[ℝ] E4 from
      fun z : H3 => mfderiv I3 I4 f z) s := by
  intro y hy
  have hfy : ContMDiffAt I3 I4 ∞ f y :=
    (hf y hy).contMDiffAt (hs.mem_nhds hy)
  have hder := hfy.mfderiv_const (m := 0) (by simp)
  have hraw : ContinuousAt (show H3 → E3 →L[ℝ] E4 from
      fun z : H3 => mfderiv I3 I4 f z) y := by
    have hc := hder.continuousAt
    change ContinuousAt (inTangentCoordinates I3 I4 id f
      (show H3 → E3 →L[ℝ] E4 from fun z : H3 => mfderiv I3 I4 f z) y) y at hc
    rw [inTangentCoordinates_model_space] at hc
    exact hc
  exact hraw.continuousWithinAt

variable {W : Type*} [TopologicalSpace W] [ChartedSpace H3 W]
variable [IsManifold I3 ∞ W]

private theorem atlas_member_mdifferentiable
    {c : OpenPartialHomeomorph W H3}
    (hc : c ∈ maximalAtlas I3 ∞ W) :
    c.MDifferentiable I3 I3 :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual coordinate representative of a smooth immersion has injective
model derivative on its target, and that operator is continuous there. -/
private theorem chart_derivative_injective_and_continuous
    {i : W -> E4} (hi : ContMDiff I3 I4 ∞ i)
    (hinj : ∀ p, Function.Injective (mfderiv I3 I4 i p))
    {c : OpenPartialHomeomorph W H3}
    (hc : c ∈ maximalAtlas I3 ∞ W) :
    (∀ y ∈ c.target,
      Function.Injective (mfderiv I3 I4 (i ∘ c.symm) y)) ∧
    ContinuousOn (show H3 → E3 →L[ℝ] E4 from
      fun y : H3 => mfderiv I3 I4 (i ∘ c.symm) y) c.target := by
  have hcM : c.MDifferentiable I3 I3 := atlas_member_mdifferentiable hc
  have hiMD : MDifferentiable I3 I4 i := hi.mdifferentiable (by simp)
  constructor
  · intro y hy
    rw [mfderiv_comp y (hiMD _) (hcM.mdifferentiableAt_symm hy)]
    exact (hinj _).comp (hcM.symm.mfderiv_injective hy)
  · exact continuousOn_model_mfderiv c.open_target
      (hi.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc))

/-- Actual chart changes give the operator identity on their actual overlap.
The point for the d-coordinate derivative is (c.symm.trans d) y. -/
private theorem chart_derivative_transition
    {i : W -> E4} (hi : ContMDiff I3 I4 ∞ i)
    {c d : OpenPartialHomeomorph W H3}
    (hc : c ∈ maximalAtlas I3 ∞ W)
    (hd : d ∈ maximalAtlas I3 ∞ W)
    {y : H3} (hy : y ∈ (c.symm.trans d).source) :
    mfderiv I3 I4 (i ∘ c.symm) y =
      (mfderiv I3 I4 (i ∘ d.symm) ((c.symm.trans d) y)).comp
        (mfderiv I3 I3 (c.symm.trans d) y) := by
  have hcM : c.MDifferentiable I3 I3 := atlas_member_mdifferentiable hc
  have hdM : d.MDifferentiable I3 I3 := atlas_member_mdifferentiable hd
  have hiMD : MDifferentiable I3 I4 i := hi.mdifferentiable (by simp)
  have hyc : y ∈ c.target := hy.1
  have hyd : c.symm y ∈ d.source := hy.2
  have ht : MDifferentiableAt I3 I3 (c.symm.trans d) y := by
    change MDifferentiableAt I3 I3 (d ∘ c.symm) y
    exact (hdM.mdifferentiableAt hyd).comp y (hcM.mdifferentiableAt_symm hyc)
  have hfd : MDifferentiableAt I3 I4 (i ∘ d.symm) ((c.symm.trans d) y) := by
    exact (hiMD _).comp _ (hdM.mdifferentiableAt_symm (d.map_source hyd))
  have heq : Filter.EventuallyEq (nhds y) (i ∘ c.symm)
      ((i ∘ d.symm) ∘ (c.symm.trans d)) := by
    filter_upwards [(c.symm.trans d).open_source.mem_nhds hy] with z hz
    change i (c.symm z) = i (d.symm (d (c.symm z)))
    have hdz : c.symm z ∈ d.source := hz.2
    have hinv : d.symm (d (c.symm z)) = c.symm z := d.left_inv hdz
    exact congrArg i hinv.symm
  have hEq :
      (mfderiv I3 I4 (i ∘ c.symm) y : E3 →L[ℝ] E4) =
        (mfderiv I3 I4 ((i ∘ d.symm) ∘ (c.symm.trans d)) y : E3 →L[ℝ] E4) :=
    heq.mfderiv_eq
  have hComp :
      (mfderiv I3 I4 ((i ∘ d.symm) ∘ (c.symm.trans d)) y : E3 →L[ℝ] E4) =
        (mfderiv I3 I4 (i ∘ d.symm) ((c.symm.trans d) y)).comp
          (mfderiv I3 I3 (c.symm.trans d) y) :=
    mfderiv_comp y hfd ht
  exact hEq.trans hComp

end M543ModelDerivativeCandidate

namespace M543TangentialReflection
/- M543 actual half-space tangential reflection. Source-only, not elaborated.
Splice in the main namespace with the pinned APIs listed in API_PINS.md.
This file supplies the actual ambient isometry, half-space homeomorphism,
both ContMDiff directions, coordinate formula, and AMBIENT determinant -1.
The model-mfderiv identification and maximal-atlas postcomposition are assigned
to the main consumer; they are not asserted as proved in this fragment. -/

noncomputable section
open scoped Manifold ContDiff Topology

private abbrev TangentialE3 := EuclideanSpace ℝ (Fin 3)

private def coordinateOneAxis3 : TangentialE3 :=
  EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

private theorem coordinateOneAxis3_ne_zero : coordinateOneAxis3 ≠ 0 := by
  intro h
  have hv := congrArg (fun x : TangentialE3 => x (1 : Fin 3)) h
  simpa [coordinateOneAxis3, EuclideanSpace.single_apply] using hv

private def ambientTangentialReflection3 : TangentialE3 ≃ₗᵢ[ℝ] TangentialE3 :=
  ((ℝ ∙ coordinateOneAxis3)ᗮ).reflection

private theorem ambientTangentialReflection3_coord (x : TangentialE3) (j : Fin 3) :
    ambientTangentialReflection3 x j = if j = 1 then -x j else x j := by
  by_cases hj : j = 1
  · subst j
    simp [ambientTangentialReflection3, coordinateOneAxis3,
      Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.norm_single,
      EuclideanSpace.single_apply] <;> ring
  · simp [ambientTangentialReflection3, coordinateOneAxis3,
      Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.norm_single,
      EuclideanSpace.single_apply, hj] <;> ring

private theorem ambientTangentialReflection3_radial (x : TangentialE3) :
    ambientTangentialReflection3 x (0 : Fin 3) = x 0 := by
  simpa using ambientTangentialReflection3_coord x (0 : Fin 3)

private theorem ambientTangentialReflection3_det :
    LinearMap.det ambientTangentialReflection3.toLinearMap = (-1 : ℝ) := by
  let K : Submodule ℝ TangentialE3 := ℝ ∙ coordinateOneAxis3
  have hdim : Module.finrank ℝ K = 1 :=
    finrank_span_singleton coordinateOneAxis3_ne_zero
  have hKK : Kᗮᗮ = K := Submodule.orthogonal_orthogonal K
  have hdimKK : Module.finrank ℝ ↥(Kᗮᗮ) = 1 :=
    (congrArg (fun S : Submodule ℝ TangentialE3 => Module.finrank ℝ S) hKK).trans hdim
  change LinearMap.det ((Kᗮ).reflection.toLinearMap) = -1
  calc
    LinearMap.det ((Kᗮ).reflection.toLinearMap) =
        (-1 : ℝ) ^ Module.finrank ℝ ↥(Kᗮᗮ) :=
      (Kᗮ).det_reflection
    _ = -1 := by rw [hdimKK, pow_one]

private theorem ambientTangentialReflection3_halfspace
    (p : EuclideanHalfSpace 3) : 0 ≤ ambientTangentialReflection3 p.val 0 := by
  rw [ambientTangentialReflection3_radial]
  exact p.property

private def halfspaceTangentialReflection3 :
    EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun p := ⟨ambientTangentialReflection3 p.val,
    ambientTangentialReflection3_halfspace p⟩
  invFun p := ⟨ambientTangentialReflection3 p.val,
    ambientTangentialReflection3_halfspace p⟩
  left_inv p := by
    apply Subtype.ext
    exact Submodule.reflection_reflection
      (K := (ℝ ∙ coordinateOneAxis3)ᗮ) p.val
  right_inv p := by
    apply Subtype.ext
    exact Submodule.reflection_reflection
      (K := (ℝ ∙ coordinateOneAxis3)ᗮ) p.val
  continuous_toFun :=
    by
      have hval : Continuous (fun p : EuclideanHalfSpace 3 =>
          ambientTangentialReflection3 p.val) :=
        ambientTangentialReflection3.continuous.comp continuous_subtype_val
      exact hval.subtype_mk (p := fun x : TangentialE3 => 0 ≤ x 0)
        (fun p : EuclideanHalfSpace 3 => ambientTangentialReflection3_halfspace p)
  continuous_invFun :=
    by
      have hval : Continuous (fun p : EuclideanHalfSpace 3 =>
          ambientTangentialReflection3 p.val) :=
        ambientTangentialReflection3.continuous.comp continuous_subtype_val
      exact hval.subtype_mk (p := fun x : TangentialE3 => 0 ≤ x 0)
        (fun p : EuclideanHalfSpace 3 => ambientTangentialReflection3_halfspace p)

private theorem halfspaceTangentialReflection3_coord
    (p : EuclideanHalfSpace 3) (j : Fin 3) :
    (halfspaceTangentialReflection3 p).val j = if j = 1 then -p.val j else p.val j :=
  ambientTangentialReflection3_coord p.val j

private theorem halfspaceTangentialReflection3_model_identity :
    (𝓡∂ 3) ∘ (halfspaceTangentialReflection3 : EuclideanHalfSpace 3 → EuclideanHalfSpace 3) =
      (ambientTangentialReflection3 : TangentialE3 → TangentialE3) ∘ (𝓡∂ 3) := by
  funext p
  rfl

private theorem halfspaceTangentialReflection3_contMDiff :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
      (halfspaceTangentialReflection3 : EuclideanHalfSpace 3 → EuclideanHalfSpace 3) := by
  have hR : ContDiff ℝ ∞
      (ambientTangentialReflection3 : TangentialE3 → TangentialE3) :=
    ambientTangentialReflection3.toLinearIsometry.contDiff
  have hambient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, TangentialE3) ∞
      ((𝓡∂ 3) ∘
        (halfspaceTangentialReflection3 : EuclideanHalfSpace 3 → EuclideanHalfSpace 3)) := by
    rw [halfspaceTangentialReflection3_model_identity]
    exact hR.contMDiff.comp (𝓡∂ 3).contMDiff
  apply contMDiff_iff_target.mpr
  refine ⟨halfspaceTangentialReflection3.continuous, ?_⟩
  intro y
  simpa only [extChartAt_self_eq] using
    (hambient.contMDiffOn
      (s := (halfspaceTangentialReflection3 : EuclideanHalfSpace 3 → EuclideanHalfSpace 3) ⁻¹'
        (extChartAt (𝓡∂ 3) y).source))

private theorem halfspaceTangentialReflection3_symm_contMDiff :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
      (halfspaceTangentialReflection3.symm : EuclideanHalfSpace 3 → EuclideanHalfSpace 3) := by
  change ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
    (halfspaceTangentialReflection3 : EuclideanHalfSpace 3 → EuclideanHalfSpace 3)
  exact halfspaceTangentialReflection3_contMDiff

end

end M543TangentialReflection

/- M543 SOURCE ONLY / UNCOMPILED private helper candidates.
   Inherit actual imports. Existing model_derivative_api artifacts are unchanged.
   These conditional lemmas do not construct the actual reflection or atlas transition. -/
open Function
open scoped Manifold ContDiff Topology

namespace M543ReflectionModelDerivativeCandidate

variable {E3 : Type*} [NormedAddCommGroup E3] [NormedSpace Real E3]
variable {H3 : Type*} [TopologicalSpace H3]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiate the literal embedding intertwining equation.
The derivative of the actual model inclusion is the identity, including at boundary points. -/
private theorem model_mfderiv_of_intertwining
    (I3 : ModelWithCorners Real E3 H3)
    (R : E3 →L[Real] E3)
    {rho : H3 -> H3} {y : H3}
    (hrho : MDifferentiableAt I3 I3 rho y)
    (hI : I3 ∘ rho = (R : E3 -> E3) ∘ I3) :
    mfderiv I3 I3 rho y = R := by
  have hmodel (z : H3) :
      mfderiv I3 𝓘(Real,E3) I3 z = ContinuousLinearMap.id Real E3 :=
    I3.hasMFDerivAt.mfderiv
  calc
    mfderiv I3 I3 rho y =
        (mfderiv I3 𝓘(Real,E3) I3 (rho y)).comp
          (mfderiv I3 I3 rho y) := by
            erw [hmodel (rho y), ContinuousLinearMap.id_comp]
    _ = mfderiv I3 𝓘(Real,E3) (I3 ∘ rho) y :=
      (mfderiv_comp y I3.mdifferentiableAt hrho).symm
    _ = mfderiv I3 𝓘(Real,E3) ((R : E3 -> E3) ∘ I3) y :=
      mfderiv_congr hI
    _ = (mfderiv 𝓘(Real,E3) 𝓘(Real,E3) R (I3 y)).comp
          (mfderiv I3 𝓘(Real,E3) I3 y) :=
      mfderiv_comp y R.mdifferentiableAt I3.mdifferentiableAt
    _ = R := by
      erw [R.mfderiv_eq, hmodel y, ContinuousLinearMap.comp_id]

/-- Pointwise form for the actual ambient linear-isometry reflection.
Only actual model-manifold differentiability and the literal intertwining identity are used. -/
private theorem reflection_mfderiv_of_intertwining
    (I3 : ModelWithCorners Real E3 H3)
    (R : E3 ≃ₗᵢ[Real] E3)
    {rho : H3 -> H3} {y : H3}
    (hrho : MDifferentiableAt I3 I3 rho y)
    (hI : ∀ z, I3 (rho z) = R (I3 z)) :
    mfderiv I3 I3 rho y = R.toLinearIsometry.toContinuousLinearMap := by
  apply model_mfderiv_of_intertwining I3 R.toLinearIsometry.toContinuousLinearMap hrho
  funext z
  exact hI z

/-- The actual smooth reflection supplies the differentiability premise internally.
Its homeomorphism, smooth inverse, and determinant remain separately established inputs. -/
private theorem reflection_mfderiv_of_contMDiff_intertwining
    (I3 : ModelWithCorners Real E3 H3)
    (R : E3 ≃ₗᵢ[Real] E3)
    {rho : H3 -> H3}
    (hrho : ContMDiff I3 I3 ∞ rho)
    (hI : ∀ z, I3 (rho z) = R (I3 z))
    (y : H3) :
    mfderiv I3 I3 rho y = R.toLinearIsometry.toContinuousLinearMap := by
  exact reflection_mfderiv_of_intertwining I3 R
    (hrho.mdifferentiable (by simp) y) hI

end M543ReflectionModelDerivativeCandidate


namespace M543ActualPositiveSmoothSubatlas
open M543FiberLinear M543TangentialReflection M543ModelDerivativeCandidate
open M543ReflectionModelDerivativeCandidate

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private abbrev Half3 := EuclideanHalfSpace 3
private abbrev Space4 := KnotHolonomy.Unknotting.SphereChart.E4
private abbrev I3 := 𝓡∂ 3
private abbrev I4 := 𝓘(ℝ,Space4)

variable {W : Type u} [TopologicalSpace W] [ChartedSpace Half3 W]
variable [IsManifold I3 ∞ W]

private def chartOperator (incl : W → Space4)
    (c : OpenPartialHomeomorph W Half3) (y : Half3) : Space3 →L[ℝ] Space4 :=
  mfderiv I3 I4 (incl ∘ c.symm) y

private def chartDelta (ambient : Basis (Fin 4) ℝ Space4) (incl : W → Space4)
    (c : OpenPartialHomeomorph W Half3) (p : W) (n : Space4) : ℝ :=
  frameDet ambient euclideanStd3 n (chartOperator incl c (c p)).toLinearMap

private def PositiveAtlas (ambient : Basis (Fin 4) ℝ Space4)
    (incl : W → Space4) (A : W → (Space4 →L[ℝ] ℝ)) :
    Set (OpenPartialHomeomorph W Half3) :=
  {c | c ∈ maximalAtlas I3 ∞ W ∧
    ∀ p ∈ c.source, ∀ n : Space4, 0 < A p n → 0 < chartDelta ambient incl c p n}

private theorem chart_operator_annihilated
    {incl : W → Space4} (hi : ContMDiff I3 I4 ∞ incl)
    (A : W → (Space4 →L[ℝ] ℝ))
    (hAnn : ∀ p, (A p).comp (mfderiv I3 I4 incl p) = 0)
    {c : OpenPartialHomeomorph W Half3} (hc : c ∈ maximalAtlas I3 ∞ W)
    {p : W} (hp : p ∈ c.source) :
    (A p).comp (chartOperator incl c (c p)) = 0 := by
  have hcM := atlas_member_mdifferentiable hc
  have hiMD := hi.mdifferentiable (by simp)
  change (A p).comp (mfderiv I3 I4 (incl ∘ c.symm) (c p)) = 0
  rw [mfderiv_comp (c p) (hiMD _) (hcM.mdifferentiableAt_symm (c.map_source hp)),
    c.left_inv hp]
  ext v
  exact congrArg (fun f : Space3 →L[ℝ] ℝ =>
    f ((mfderiv I3 I3 c.symm (c p)) v)) (hAnn p)

private theorem frameDet_continuous
    (ambient : Basis (Fin 4) ℝ Space4) (n : Space4) :
    Continuous (fun L : Space3 →L[ℝ] Space4 =>
      frameDet ambient euclideanStd3 n L.toLinearMap) := by
  let F : (Space3 →L[ℝ] Space4) → Fin 4 → Space4 :=
    fun L => normalFrame euclideanStd3 n L.toLinearMap
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_const
    · change Continuous (fun L : Space3 →L[ℝ] Space4 => L (euclideanStd3 k))
      exact continuous_id.clm_apply continuous_const
  have hM := ambient.continuous_toMatrix.comp hF
  have hDet := hM.matrix_det
  change Continuous (fun L : Space3 →L[ℝ] Space4 =>
    (ambient.toMatrix (normalFrame euclideanStd3 n L.toLinearMap)).det) at hDet
  simpa only [frameDet, Basis.det_apply] using hDet

private theorem chartDelta_continuousOn
    {incl : W → Space4} (hi : ContMDiff I3 I4 ∞ incl)
    (hinj : ∀ p, Injective (mfderiv I3 I4 incl p))
    (ambient : Basis (Fin 4) ℝ Space4)
    {c : OpenPartialHomeomorph W Half3} (hc : c ∈ maximalAtlas I3 ∞ W)
    (n : Space4) : ContinuousOn (fun p => chartDelta ambient incl c p n) c.source := by
  have hL := (chart_derivative_injective_and_continuous hi hinj hc).2
  have hLc := hL.comp c.continuousOn (fun p hp => c.map_source hp)
  exact (frameDet_continuous ambient n).comp_continuousOn hLc

private def reflectedChart (c : OpenPartialHomeomorph W Half3) :
    OpenPartialHomeomorph W Half3 :=
  c.trans halfspaceTangentialReflection3.toOpenPartialHomeomorph

private theorem reflectedChart_maximal
    {c : OpenPartialHomeomorph W Half3} (hc : c ∈ maximalAtlas I3 ∞ W) :
    reflectedChart c ∈ maximalAtlas I3 ∞ W := by
  apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn (reflectedChart c)).2
  constructor
  · change ContMDiffOn I3 I3 ∞
      (halfspaceTangentialReflection3 ∘ c) (reflectedChart c).source
    exact halfspaceTangentialReflection3_contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc).mono (fun _ hx => hx.1))
  · change ContMDiffOn I3 I3 ∞
      (c.symm ∘ halfspaceTangentialReflection3.symm) (reflectedChart c).target
    apply (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      halfspaceTangentialReflection3_symm_contMDiff.contMDiffOn
    intro y hy
    change y ∈ Set.univ ∩ halfspaceTangentialReflection3.symm ⁻¹' c.target at hy
    exact hy.2

private theorem reflectedChart_source {c : OpenPartialHomeomorph W Half3}
    {p : W} (hp : p ∈ c.source) : p ∈ (reflectedChart c).source :=
  ⟨hp,Set.mem_univ _⟩

private theorem reflectedChart_delta
    {incl : W → Space4} (hi : ContMDiff I3 I4 ∞ incl)
    (ambient : Basis (Fin 4) ℝ Space4)
    {c : OpenPartialHomeomorph W Half3} (hc : c ∈ maximalAtlas I3 ∞ W)
    {p : W} (hp : p ∈ c.source) (n : Space4) :
    chartDelta ambient incl (reflectedChart c) p n = -chartDelta ambient incl c p n := by
  let rho := halfspaceTangentialReflection3
  let R := ambientTangentialReflection3.toLinearIsometry.toContinuousLinearMap
  have hRder (y : Half3) : mfderiv I3 I3 rho.symm y = R := by
    apply reflection_mfderiv_of_contMDiff_intertwining I3 ambientTangentialReflection3
      halfspaceTangentialReflection3_symm_contMDiff
    intro z
    rfl
  have hcM := atlas_member_mdifferentiable hc
  have hf : MDifferentiableAt I3 I4 (incl ∘ c.symm) (c p) :=
    ((hi.mdifferentiable (by simp)) _).comp (c p)
      (hcM.mdifferentiableAt_symm (c.map_source hp))
  have hf' : MDifferentiableAt I3 I4 (incl ∘ c.symm) (rho.symm (rho (c p))) := by
    simpa only [Homeomorph.symm_apply_apply] using hf
  have hder : chartOperator incl (reflectedChart c) ((reflectedChart c) p) =
      (chartOperator incl c (c p)).comp R := by
    change mfderiv I3 I4 ((incl ∘ c.symm) ∘ rho.symm) (rho (c p)) =
      (mfderiv I3 I4 (incl ∘ c.symm) (c p)).comp R
    rw [mfderiv_comp _ hf'
      ((halfspaceTangentialReflection3_symm_contMDiff.mdifferentiable (by simp)) _),
      Homeomorph.symm_apply_apply, hRder]
    rfl
  change frameDet ambient euclideanStd3 n
      (chartOperator incl (reflectedChart c) ((reflectedChart c) p)).toLinearMap = _
  rw [hder]
  change frameDet ambient euclideanStd3 n
      ((chartOperator incl c (c p)).toLinearMap.comp ambientTangentialReflection3.toLinearMap) =
    -frameDet ambient euclideanStd3 n (chartOperator incl c (c p)).toLinearMap
  rw [tangent_transition_formula,ambientTangentialReflection3_det,mul_neg_one]

private theorem positive_normal_clm_exists (a : Space4 →L[ℝ] ℝ) (ha : a ≠ 0) :
    ∃ n : Space4, 0 < a n := by
  apply positive_normal_exists a.toLinearMap
  intro h
  apply ha
  ext x
  exact congrArg (fun f : Space4 →ₗ[ℝ] ℝ => f x) h

private theorem exists_maximal_chart_positive_at
    (ambient : Basis (Fin 4) ℝ Space4) {incl : W → Space4}
    (hi : ContMDiff I3 I4 ∞ incl) (hinj : ∀ p, Injective (mfderiv I3 I4 incl p))
    (A : W → (Space4 →L[ℝ] ℝ))
    (hAnn : ∀ p, (A p).comp (mfderiv I3 I4 incl p) = 0)
    (p : W) (n : Space4) (hn : 0 < A p n) :
    ∃ c : OpenPartialHomeomorph W Half3, c ∈ maximalAtlas I3 ∞ W ∧
      p ∈ c.source ∧ 0 < chartDelta ambient incl c p n := by
  let c := chartAt Half3 p
  have hc : c ∈ maximalAtlas I3 ∞ W := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source Half3 p
  have hL := (chart_derivative_injective_and_continuous hi hinj hc).1 (c p) (c.map_source hp)
  have hAnnC := chart_operator_annihilated hi A hAnn hc hp
  have hAnnLin : (A p).toLinearMap.comp (chartOperator incl c (c p)).toLinearMap = 0 :=
    congrArg (fun f : Space3 →L[ℝ] ℝ => f.toLinearMap) hAnnC
  have hnz : chartDelta ambient incl c p n ≠ 0 :=
    frameDet_ne_zero ambient euclideanStd3 (chartOperator incl c (c p)).toLinearMap
      (A p).toLinearMap n hL hAnnLin hn
  by_cases hpos : 0 < chartDelta ambient incl c p n
  · exact ⟨c,hc,hp,hpos⟩
  · refine ⟨reflectedChart c,reflectedChart_maximal hc,reflectedChart_source hp,?_⟩
    rw [reflectedChart_delta hi ambient hc hp n]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hnz)

/- Core conclusion 1: the literal positive subset of the SAME smooth maximal
atlas covers W. All actual derivative/normal/reflection inputs are supplied above. -/
private theorem actual_positive_subatlas_covers
    (ambient : Basis (Fin 4) ℝ Space4) {incl : W → Space4}
    (hi : ContMDiff I3 I4 ∞ incl) (hinj : ∀ p, Injective (mfderiv I3 I4 incl p))
    (A : W → (Space4 →L[ℝ] ℝ)) (hA : Continuous A) (hANe : ∀ p, A p ≠ 0)
    (hAnn : ∀ p, (A p).comp (mfderiv I3 I4 incl p) = 0) :
    ∀ p : W, ∃ c ∈ PositiveAtlas ambient incl A, p ∈ c.source := by
  intro p
  obtain ⟨n,hn⟩ := positive_normal_clm_exists (A p) (hANe p)
  obtain ⟨c,hc,hpc,hdp⟩ := exists_maximal_chart_positive_at ambient hi hinj A hAnn p n hn
  let U0 : Set W := c.source ∩ (fun q => chartDelta ambient incl c q n) ⁻¹' Set.Ioi 0
  let UA : Set W := {q | 0 < A q n}
  let U : Set W := U0 ∩ UA
  have hU0 : IsOpen U0 :=
    (chartDelta_continuousOn hi hinj ambient hc n).isOpen_inter_preimage c.open_source isOpen_Ioi
  have hUA : IsOpen UA := isOpen_lt continuous_const (hA.clm_apply continuous_const)
  have hU : IsOpen U := hU0.inter hUA
  have hpU : p ∈ U := ⟨⟨hpc,hdp⟩,hn⟩
  let d := c.restr U
  have hd : d ∈ maximalAtlas I3 ∞ W :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ I3) hc hU
  refine ⟨d,⟨hd,?_⟩,?_⟩
  · intro q hqd n' hn'
    have hqc : q ∈ c.source := hqd.1
    have hqU : q ∈ U := interior_subset hqd.2
    have hLn := (chart_derivative_injective_and_continuous hi hinj hc).1 (c q) (c.map_source hqc)
    have hAc := chart_operator_annihilated hi A hAnn hc hqc
    have hAcLin := congrArg (fun f : Space3 →L[ℝ] ℝ => f.toLinearMap) hAc
    change 0 < frameDet ambient euclideanStd3 n'
      (chartOperator incl c (c q)).toLinearMap
    rw [normal_replacement_formula ambient euclideanStd3
      (chartOperator incl c (c q)).toLinearMap (A q).toLinearMap n n' hLn hAcLin hqU.2]
    exact mul_pos (div_pos hn' hqU.2) hqU.1.2
  · change p ∈ c.source ∩ interior U
    rw [hU.interior_eq]
    exact ⟨hpc,hpU⟩

/- Core conclusion 2: positive charts have positive ACTUAL MODEL transition
mfderiv determinant at every overlap point, including radial-coordinate zero. -/
private theorem actual_positive_subatlas_transition_det_pos
    (ambient : Basis (Fin 4) ℝ Space4) {incl : W → Space4}
    (hi : ContMDiff I3 I4 ∞ incl) (hinj : ∀ p, Injective (mfderiv I3 I4 incl p))
    (A : W → (Space4 →L[ℝ] ℝ)) (hANe : ∀ p, A p ≠ 0)
    (hAnn : ∀ p, (A p).comp (mfderiv I3 I4 incl p) = 0) :
    ∀ c ∈ PositiveAtlas ambient incl A, ∀ d ∈ PositiveAtlas ambient incl A,
      ∀ y ∈ (c.symm.trans d).source,
        0 < LinearMap.det (mfderiv I3 I3 (c.symm.trans d) y).toLinearMap := by
  intro c hc d hd y hy
  let p := c.symm y
  have hpc : p ∈ c.source := c.map_target hy.1
  have hpd : p ∈ d.source := hy.2
  have hcy : c p = y := c.right_inv hy.1
  obtain ⟨n,hn⟩ := positive_normal_clm_exists (A p) (hANe p)
  let Le := chartOperator incl c y
  let Ld := chartOperator incl d ((c.symm.trans d) y)
  let T := mfderiv I3 I3 (c.symm.trans d) y
  have hLe : Injective Le :=
    (chart_derivative_injective_and_continuous hi hinj hc.1).1 y hy.1
  have hLd : Injective Ld :=
    (chart_derivative_injective_and_continuous hi hinj hd.1).1 _ (d.map_source hpd)
  have hAe : (A p).comp Le = 0 := by
    simpa only [Le,hcy] using chart_operator_annihilated hi A hAnn hc.1 hpc
  have hAd : (A p).comp Ld = 0 := by
    exact chart_operator_annihilated hi A hAnn hd.1 hpd
  have hT : Le = Ld.comp T := chart_derivative_transition hi hc.1 hd.1 hy
  have hde : 0 < frameDet ambient euclideanStd3 n Le.toLinearMap := by
    simpa only [chartDelta,hcy,Le] using hc.2 p hpc n hn
  have hdd : 0 < frameDet ambient euclideanStd3 n Ld.toLinearMap := by
    exact hd.2 p hpd n hn
  have heLin := congrArg (fun f : Space3 →L[ℝ] ℝ => f.toLinearMap) hAe
  have hdLin := congrArg (fun f : Space3 →L[ℝ] ℝ => f.toLinearMap) hAd
  have htLin := congrArg (fun f : Space3 →L[ℝ] Space4 => f.toLinearMap) hT
  have h := cooriented_transition_determinant ambient euclideanStd3
    Le.toLinearMap Ld.toLinearMap (A p).toLinearMap (A p).toLinearMap
    n n T.toLinearMap 1 hLe hLd heLin hdLin (by simp) zero_lt_one hn hn htLin
  rcases h with ⟨_,_,_,_,_,coef,hcoef,hfactor,hratio,hsign,hpositive⟩
  exact hpositive ⟨hde,hdd⟩

private structure ActualPositiveSmoothSubatlas
    (ambient : Basis (Fin 4) ℝ Space4) (incl : W → Space4)
    (A : W → (Space4 →L[ℝ] ℝ)) where
  charts : Set (OpenPartialHomeomorph W Half3)
  charts_literal : charts = PositiveAtlas ambient incl A
  subset_smooth_maximalAtlas : charts ⊆ maximalAtlas I3 ∞ W
  covers : ∀ p : W, ∃ c ∈ charts, p ∈ c.source
  transition_positive : ∀ c ∈ charts, ∀ d ∈ charts,
    ∀ y ∈ (c.symm.trans d).source,
      0 < LinearMap.det (mfderiv I3 I3 (c.symm.trans d) y).toLinearMap

/- Core conclusion 3: package the ACTUAL literal positive subatlas. This is
not an assumed OrientedAtlas and not Module.Oriented mislabeled as global data. -/
private def actual_positive_smooth_subatlas
    (ambient : Basis (Fin 4) ℝ Space4) {incl : W → Space4}
    (hi : ContMDiff I3 I4 ∞ incl) (hinj : ∀ p, Injective (mfderiv I3 I4 incl p))
    (A : W → (Space4 →L[ℝ] ℝ)) (hA : Continuous A) (hANe : ∀ p, A p ≠ 0)
    (hAnn : ∀ p, (A p).comp (mfderiv I3 I4 incl p) = 0) :
    ActualPositiveSmoothSubatlas ambient incl A where
  charts := PositiveAtlas ambient incl A
  charts_literal := rfl
  subset_smooth_maximalAtlas := fun _ hc => hc.1
  covers := actual_positive_subatlas_covers ambient hi hinj A hA hANe hAnn
  transition_positive := actual_positive_subatlas_transition_det_pos ambient hi hinj A hANe hAnn

end M543ActualPositiveSmoothSubatlas

/- END exact M543 private namespace bodies -/

namespace M549OriginalAmbientBasis
open KnotHolonomy.Unknotting.SphereChart (E4)

private def stdPlane : Basis (Fin 2) ℝ Plane := PiLp.basisFun 2 ℝ (Fin 2)

private def originalAmbientBasis (e : (Plane × Plane) ≃L[ℝ] E4) : Basis (Fin 4) ℝ E4 :=
  ((stdPlane.prod stdPlane).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv

private theorem originalAmbientBasis_columns (e : (Plane × Plane) ≃L[ℝ] E4) :
    originalAmbientBasis e 0 = e (PiLp.single 2 (0 : Fin 2) (1 : ℝ),0) ∧
    originalAmbientBasis e 1 = e (PiLp.single 2 (1 : Fin 2) (1 : ℝ),0) ∧
    originalAmbientBasis e 2 = e (0,PiLp.single 2 (0 : Fin 2) (1 : ℝ)) ∧
    originalAmbientBasis e 3 = e (0,PiLp.single 2 (1 : Fin 2) (1 : ℝ)) := by
  let q : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hprodLeft (i : Fin 2) :
      (stdPlane.prod stdPlane) (Sum.inl i) = (stdPlane i, 0) :=
    Prod.ext
      (Module.Basis.prod_apply_inl_fst stdPlane stdPlane i)
      (Module.Basis.prod_apply_inl_snd stdPlane stdPlane i)
  have hprodRight (i : Fin 2) :
      (stdPlane.prod stdPlane) (Sum.inr i) = (0, stdPlane i) :=
    Prod.ext
      (Module.Basis.prod_apply_inr_fst stdPlane stdPlane i)
      (Module.Basis.prod_apply_inr_snd stdPlane stdPlane i)
  have hleft (i : Fin 2) :
      originalAmbientBasis e (q (Sum.inl i)) = e (stdPlane i, 0) := by
    change e (((stdPlane.prod stdPlane).reindex q) (q (Sum.inl i))) = _
    calc
      e (((stdPlane.prod stdPlane).reindex q) (q (Sum.inl i))) =
          e ((stdPlane.prod stdPlane) (q.symm (q (Sum.inl i)))) :=
        congrArg e ((stdPlane.prod stdPlane).reindex_apply q (q (Sum.inl i)))
      _ = e ((stdPlane.prod stdPlane) (Sum.inl i)) :=
        congrArg (fun k : Fin 2 ⊕ Fin 2 => e ((stdPlane.prod stdPlane) k))
          (q.symm_apply_apply (Sum.inl i))
      _ = e (stdPlane i, 0) := congrArg e (hprodLeft i)
  have hright (i : Fin 2) :
      originalAmbientBasis e (q (Sum.inr i)) = e (0, stdPlane i) := by
    change e (((stdPlane.prod stdPlane).reindex q) (q (Sum.inr i))) = _
    calc
      e (((stdPlane.prod stdPlane).reindex q) (q (Sum.inr i))) =
          e ((stdPlane.prod stdPlane) (q.symm (q (Sum.inr i)))) :=
        congrArg e ((stdPlane.prod stdPlane).reindex_apply q (q (Sum.inr i)))
      _ = e ((stdPlane.prod stdPlane) (Sum.inr i)) :=
        congrArg (fun k : Fin 2 ⊕ Fin 2 => e ((stdPlane.prod stdPlane) k))
          (q.symm_apply_apply (Sum.inr i))
      _ = e (0, stdPlane i) := congrArg e (hprodRight i)
  have q00 : q (Sum.inl (0 : Fin 2)) = (0 : Fin 4) := by
    apply Fin.ext
    rfl
  have q01 : q (Sum.inl (1 : Fin 2)) = (1 : Fin 4) := by
    apply Fin.ext
    rfl
  have q10 : q (Sum.inr (0 : Fin 2)) = (2 : Fin 4) := by
    apply Fin.ext
    rfl
  have q11 : q (Sum.inr (1 : Fin 2)) = (3 : Fin 4) := by
    apply Fin.ext
    rfl
  exact ⟨by simpa only [q00, stdPlane, PiLp.basisFun_apply] using hleft (0 : Fin 2),
    by simpa only [q01, stdPlane, PiLp.basisFun_apply] using hleft (1 : Fin 2),
    by simpa only [q10, stdPlane, PiLp.basisFun_apply] using hright (0 : Fin 2),
    by simpa only [q11, stdPlane, PiLp.basisFun_apply] using hright (1 : Fin 2)⟩

private def PositiveAtlasConclusion {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W]
    (e : (Plane × Plane) ≃L[ℝ] E4) (incl : W → E4) (A : W → (E4 →L[ℝ] ℝ)) : Prop :=
  let ambient := originalAmbientBasis e
  let std3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := PiLp.basisFun 2 ℝ (Fin 3)
  ∃ Cw : Set (OpenPartialHomeomorph W (EuclideanHalfSpace 3)),
    Cw ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W ∧
    (∀ p : W, ∃ d ∈ Cw, p ∈ d.source) ∧
    (∀ d1 ∈ Cw, ∀ d2 ∈ Cw, ∀ y ∈ (d1.symm.trans d2).source,
      0 < LinearMap.det (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
    (∀ d ∈ Cw, ∀ p ∈ d.source, ∀ n : E4, 0 < A p n →
      0 < ambient.det (Fin.cons n (fun j : Fin 3 =>
        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) (incl ∘ d.symm) (d p)) (std3 j))))

end M549OriginalAmbientBasis

namespace M549OriginalAmbientBasis
open KnotHolonomy.Unknotting.SphereChart (E4)

/-- Internal actual consumer: SAME existing CS and SAME conormal are supplied
by the ONE original-P producer; no positive atlas/transition provider is assumed. -/
private theorem actual_positive_atlas_from_coorientation
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (e : (Plane × Plane) ≃L[ℝ] E4) (incl : W → E4)
    (hi : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl)
    (hinj : ∀ p, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl p))
    (A : W → (E4 →L[ℝ] ℝ)) (hA : Continuous A) (hANe : ∀ p, A p ≠ 0)
    (hAnn : ∀ p, (A p).comp (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl p) = 0) :
    PositiveAtlasConclusion e incl A := by
  let pack := M543ActualPositiveSmoothSubatlas.actual_positive_smooth_subatlas
    (originalAmbientBasis e) hi hinj A hA hANe hAnn
  dsimp only [PositiveAtlasConclusion]
  refine ⟨pack.charts,pack.subset_smooth_maximalAtlas,pack.covers,pack.transition_positive,?_⟩
  intro d hd p hp n hn
  have hd' : d ∈ M543ActualPositiveSmoothSubatlas.PositiveAtlas
      (originalAmbientBasis e) incl A := by
    rw [← pack.charts_literal]
    exact hd
  have hFrame := hd'.2 p hp n hn
  change 0 < (originalAmbientBasis e).det (Fin.cons n
    (fun j : Fin 3 => (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4)
      (incl ∘ d.symm) (d p)) ((PiLp.basisFun 2 ℝ (Fin 3)) j))) at hFrame
  exact hFrame

end M549OriginalAmbientBasis

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
open KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance
open KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
open KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
open KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap
open KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog
open KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPagePositiveAtlas

/- Complete original-P contract, literal reverse-append preserving all 34519
parent bytes. New atlas lies in the SAME csW/A scope and uses actual model mfderiv. -/
open scoped unitInterval InnerProductSpace
theorem ball_safe_packet_actual_compact_page_positive_atlas :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            (∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               (∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1) ∧
             let ExteriorClosed : Type := {x : O // 1 ≤ ‖x.val‖}
             ∃ Lbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed, (Lbar x : AddCircle (1 : ℝ)) =
                 Gpolar (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, ∀ y : Outside,
                 (outIncl y).down = x.val → Lbar x = L y) ∧
             ∃ Mbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Mbar x : AddCircle (1 : ℝ)) = PsiSmooth (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, x.val ∈ S → Mbar x = Lbar x) ∧
             ∃ rho : ℝ, 0 < rho ∧ rho < delta / 2 ∧ rho < epsilonTube / 32 ∧
             let Cprotect : Set SphereChart.E4 :=
               (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                 {z : P.Sigma × SphereChart.E4 |
                   z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
             ∃ gauge : SphereChart.E4 → ℝ,
               ContDiff ℝ ∞ gauge ∧
               (∀ p : P.Sigma, ∀ v : SphereChart.E4,
                 v ∈ normalPlane P.Sigma P.iSigma p → ‖v‖ ≤ epsilonTube / 16 →
                   gauge (P.iSigma p + v) = angleInfinity p) ∧
               (∀ x : SphereChart.E4, x ∉ Csmall → gauge x = 0) ∧
             ∃ dSmooth : O → ℝ,
               ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ dSmooth ∧
               (∀ x : O, x.val ∈ Cprotect → dSmooth x = 0) ∧
             ∃ PsiRot : C(Z,Circle),
               (∀ x : Z, PsiRot x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSmooth x) ∧
             ∃ PsiSafe : C(Z,Circle),
               ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                 (fun x : O => PsiSafe (ULift.up x)) ∧
               (∀ x : Z, PsiSafe x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((dSmooth x.down - gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth x) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho → PsiSafe (Ejoint rv) =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho →
                   (PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
               (∀ x : O, 1 ≤ ‖x.val‖ → PsiSafe (ULift.up x) ≠ 1) ∧
             ∃ Lsafe : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Lsafe x : AddCircle (1 : ℝ)) = PsiSafe (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed,
                 -(63 / 64 : ℝ) < Lsafe x ∧ Lsafe x < -(1 / 64 : ℝ)) ∧
             ∃ homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot,
               (∀ tx : I × Z, homRotate tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-(tx.1 : ℝ) * gauge tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth tx.2) ∧
             ∃ homSafe : ContinuousMap.Homotopy PsiRot PsiSafe,
               (∀ tx : I × Z, homSafe tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (((tx.1 : ℝ) * dSmooth tx.2.down : ℝ) : AddCircle (1 : ℝ)) *
                     PsiRot tx.2) ∧
               (∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x) ∧
               ∃ sigmaProtect : ℝ, 0 < sigmaProtect ∧ 2 * sigmaProtect < rho ∧
               let Csigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ sigmaProtect}
               let Usigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ < sigmaProtect}
               IsCompact Csigma ∧ IsClosed Csigma ∧ IsOpen Usigma ∧
               ∃ kappa : SphereChart.E4 → ℝ,
                 ContDiff ℝ ∞ kappa ∧ HasCompactSupport kappa ∧
                 tsupport kappa ⊆ {x : SphereChart.E4 | ‖x‖ < 1 ∧ x ∉ Csigma} ∧
                 (∀ x : SphereChart.E4, 1 ≤ ‖x‖ → kappa x = 0) ∧
                 (∀ x : SphereChart.E4, x ∈ Usigma → kappa x = 0) ∧
               ∃ PsiReg : C(Z,Circle),
                 ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                   (fun x : O => PsiReg (ULift.up x)) ∧
                 (∀ x : Z, PsiReg x =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-kappa x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSafe x) ∧
                 (∀ x : Z, (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   PsiReg x = PsiSafe x) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect → PsiReg (Ejoint rv) =
                     AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                       ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect →
                     (PsiReg (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
                 (∀ x : O, 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
               ∃ homReg : ContinuousMap.Homotopy PsiSafe PsiReg,
                 (∀ tx : I × Z, homReg tx =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-(tx.1 : ℝ) * kappa tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                       PsiSafe tx.2) ∧
                 (∀ (t : I) (x : Z), (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   homReg (t,x) = PsiSafe x) ∧
               ∃ (V : Set SphereChart.E4) (hV : IsOpen V) (hVO : V ⊆ P.Kᶜ),
                 (∀ x : O, PsiReg (ULift.up x) = 1 → x.val ∈ V) ∧
               ∃ fReg : SphereChart.E4 → ℝ,
                 ContDiffOn ℝ ∞ fReg V ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     (fReg x : AddCircle (1 : ℝ)) =
                       PsiReg (ULift.up (⟨x,hVO hx⟩ : O))) ∧
                 (∀ x : SphereChart.E4, x ∈ V → |fReg x| < (1/4 : ℝ)) ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : O)) = 1) ∧
                 (∀ x : SphereChart.E4, x ∈ V → fReg x = 0 →
                   fderiv ℝ fReg x ≠ 0) ∧
                 let S : Set SphereChart.E4 :=
                   P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                     PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                 let W : Type u := ULift.{u} ↥S
                 let incl : W → SphereChart.E4 := fun w => w.down.val
                 IsClosed S ∧ IsCompact S ∧
                 S ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
                 CompactSpace W ∧ _root_.Topology.IsEmbedding incl ∧
                 ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
                   letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                   IsManifold (𝓡∂ 3) ∞ W ∧
                   ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ incl ∧
                   (∀ p : W, Function.Injective
                     (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl p)) ∧
                   ModelWithCorners.boundary («I» := (𝓡∂ 3)) W =
                     {w : W | incl w ∈ P.K} ∧
                   ∃ b : P.Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W),
                     (∀ p : P.Sigma, incl (b p).val = P.iSigma p) ∧
                     ∃ A : W → (SphereChart.E4 →L[ℝ] ℝ),
                       Continuous A ∧ (∀ w : W, A w ≠ 0) ∧
                       (∀ w : W, (A w).comp
                         (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl w) = 0) ∧
                       (∀ p : P.Sigma,
                         0 < A ((b p).val) (quarterTurn p (nuInward p))) ∧
                       let ambient : Basis (Fin 4) ℝ SphereChart.E4 :=
                         (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                           (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                             (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                       let std3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                         PiLp.basisFun 2 ℝ (Fin 3)
                       ∃ Cw : Set (OpenPartialHomeomorph W (EuclideanHalfSpace 3)),
                         Cw ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W ∧
                         (∀ p : W, ∃ d ∈ Cw, p ∈ d.source) ∧
                         (∀ d1 ∈ Cw, ∀ d2 ∈ Cw,
                           ∀ y ∈ (d1.symm.trans d2).source,
                             0 < LinearMap.det
                               (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                         (∀ d ∈ Cw, ∀ p ∈ d.source, ∀ n : SphereChart.E4,
                           0 < A p n →
                             0 < ambient.det (Fin.cons n
                               (fun j : Fin 3 =>
                                 (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4)
                                   (incl ∘ d.symm) (d p)) (std3 j))))
) := by
  classical
  intro e c m hm h2 w P
  have hParent :=
    Task0304ActualCompactPageCoorientation.ball_safe_packet_actual_compact_page_coorientation
      e c m hm h2 w P
  rcases hParent with ⟨cSigma,hParent⟩
  letI : ChartedSpace Plane P.Sigma := cSigma
  refine ⟨cSigma,?_⟩
  rcases hParent with ⟨hM,hParent⟩
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨hM,?_⟩
  rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
  refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
  refine ⟨hAgree,mu,F,?_⟩
  rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
  refine ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,?_⟩
  refine ⟨muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,?_⟩
  rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
  refine ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,?_⟩
  refine ⟨hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,?_⟩
  rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
  refine ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,?_⟩
  refine ⟨hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,?_⟩
  as_aux_lemma =>
    rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
    refine ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,?_⟩
    refine ⟨hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,?_⟩
    rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
    refine ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,?_⟩
    refine ⟨hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,?_⟩
    rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
    refine ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,?_⟩
    refine ⟨aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,?_⟩
    rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
    refine ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,?_⟩
    refine ⟨hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,?_⟩
    as_aux_lemma =>
      rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
      refine ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,?_⟩
      refine ⟨Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,?_⟩
      rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
      refine ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,?_⟩
      refine ⟨PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,?_⟩
      rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
        sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
        hKappaSupport,hParent⟩
      refine ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,sigmaProtect,hSigma,?_⟩
      refine ⟨hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,hKappaSupport,?_⟩
      rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
        hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
      refine ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,hRegGerm,hRegRay,?_⟩
      refine ⟨hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,?_⟩
      rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
      refine ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,?_⟩
      as_aux_lemma =>
        let S : Set SphereChart.E4 := P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
          PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
        let W : Type u := ULift.{u} ↥S
        let incl : W → SphereChart.E4 := fun w => w.down.val
        rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
        letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
        refine ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,?_⟩
        rcases hParent with ⟨hManifoldW,hSmoothIncl,hImmersionW,hBoundaryW,boundaryMap,hParent⟩
        letI : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
        letI : CompactSpace W := hCompactW
        refine ⟨hManifoldW,hSmoothIncl,hImmersionW,hBoundaryW,boundaryMap,?_⟩
        rcases hParent with ⟨hBoundaryMap,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaPositive⟩
        refine ⟨hBoundaryMap,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaPositive,?_⟩
        change M549OriginalAmbientBasis.PositiveAtlasConclusion e incl alpha
        exact M549OriginalAmbientBasis.actual_positive_atlas_from_coorientation
          e incl hSmoothIncl hImmersionW alpha hAlphaCont hAlphaNZ hAlphaAnn

end KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPagePositiveAtlas
