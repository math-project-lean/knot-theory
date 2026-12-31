import KnotHolonomy.Unknotting.DiagramEquivalence.JetPerturbation
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift

/-!
# Actual smooth angular jets for planar movies

Angular jets are repeated actual directional derivatives of the joint angular
family. Their affine dependence on perturbation coefficients is proved using
actual iterated derivatives, then identified with the verified joint jet CLM.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieJets

section AngularCalculus
variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual repeated differentiation in the last, angular, coordinate. -/
def angularJet (n : ℕ) (f : A × ℝ → V) : A × ℝ → V :=
  match n with
  | 0 => f
  | n + 1 => fun p => fderiv ℝ (angularJet n f) p (0, 1)

theorem angularJet_contDiff {f : A × ℝ → V} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (angularJet n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem angularJet_hasDerivAt {f : A × ℝ → V} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (a : A) (θ : ℝ) :
    HasDerivAt (fun s => angularJet n f (a, s)) (angularJet (n + 1) f (a, θ)) θ :=
  ((angularJet_contDiff hf n).differentiable (by simp) (a, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ a).prodMk (hasDerivAt_id θ))

/-- These are literally the iterated derivatives of the actual angular slice. -/
theorem angularJet_eq_iteratedDeriv {f : A × ℝ → V} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (a : A) (θ : ℝ) :
    angularJet n f (a, θ) = iteratedDeriv n (fun s => f (a, s)) θ := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih =>
    have he : iteratedDeriv n (fun s => f (a, s)) = fun s => angularJet n f (a, s) :=
      funext (fun s => (ih s).symm)
    rw [iteratedDeriv_succ, he]
    exact (angularJet_hasDerivAt hf n a θ).deriv.symm
end AngularCalculus

abbrev Param := JetPerturbation.VectorCoeffJet
abbrev Space := PlanarLift.Space
abbrev Plane := PlanarLift.Plane
abbrev Homotopy := ℝ × Circle → Space
abbrev AngleConfig (n : ℕ) := ℝ × (Fin n → ℝ)
abbrev JetData (n : ℕ) := Fin n → Fin 4 → Plane

def beta (t : ℝ) : ℝ := t^2 * (1-t)^2
@[simp] theorem beta_zero : beta 0 = 0 := by norm_num [beta]
@[simp] theorem beta_one : beta 1 = 0 := by norm_num [beta]
theorem beta_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : beta t ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (ne_of_gt ht.1)) (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt ht.2)))
theorem beta_contDiff : ContDiff ℝ ∞ beta :=
  (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)

/-- The actual endpoint-preserving perturbation of the spatial family. -/
def perturb (H : Homotopy) (a : Param) (t : ℝ) (z : Circle) : Space :=
  H (t,z) + beta t • JetPerturbation.vectorEval a z

@[simp] theorem perturb_zero (H : Homotopy) (a : Param) (z : Circle) :
    perturb H a 0 z = H (0,z) := by simp [perturb]
@[simp] theorem perturb_one (H : Homotopy) (a : Param) (z : Circle) :
    perturb H a 1 z = H (1,z) := by simp [perturb]

def baseAngular (H : Homotopy) (x : ℝ × ℝ) : Space := H (x.1, Circle.exp x.2)
def fullAngular (H : Homotopy) (w : (Param × ℝ) × ℝ) : Space :=
  perturb H w.1.1 w.1.2 (Circle.exp w.2)

def spaceJet (H : Homotopy) (n : ℕ) (w : Param × (ℝ × ℝ)) : Space :=
  angularJet n (fullAngular H) ((w.1,w.2.1),w.2.2)
def planeJet (H : Homotopy) (n : ℕ) (w : Param × (ℝ × ℝ)) : Plane :=
  PlanarLift.projection (spaceJet H n w)

def baseJet (H : Homotopy) (n : ℕ) (x : ℝ × ℝ) : Space := angularJet n (baseAngular H) x

variable {H : Homotopy}
variable (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)

include hH in
theorem baseAngular_contDiff : ContDiff ℝ ∞ (baseAngular H) := by
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun x : ℝ × ℝ => (x.1, Circle.exp x.2)) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.prodMk
      (contMDiff_circleExp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff)
  exact (hH.comp hp).contDiff

theorem evalAngular_contDiff :
    ContDiff ℝ ∞ (fun p : Param × ℝ => JetPerturbation.vectorEval p.1 (Circle.exp p.2)) := by
  have hp : ContMDiff 𝓘(ℝ, Param × ℝ) (𝓘(ℝ, Param).prod (𝓡 1)) ∞
      (fun p : Param × ℝ => (p.1, Circle.exp p.2)) :=
    (ContinuousLinearMap.fst ℝ Param ℝ).contMDiff.prodMk
      (contMDiff_circleExp.comp (ContinuousLinearMap.snd ℝ Param ℝ).contMDiff)
  exact (JetPerturbation.vectorEval_contMDiff.comp hp).contDiff

include hH in
theorem fullAngular_contDiff : ContDiff ℝ ∞ (fullAngular H) := by
  exact ((baseAngular_contDiff hH).comp (contDiff_fst.snd.prodMk contDiff_snd)).add
    ((beta_contDiff.comp contDiff_fst.snd).smul
      (evalAngular_contDiff.comp (contDiff_fst.fst.prodMk contDiff_snd)))

include hH in
theorem spaceJet_contDiff (n : ℕ) : ContDiff ℝ ∞ (spaceJet H n) :=
  (angularJet_contDiff (fullAngular_contDiff hH) n).comp
    ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)

include hH in
theorem planeJet_contDiff (n : ℕ) : ContDiff ℝ ∞ (planeJet H n) :=
  PlanarLift.projection.contDiff.comp (spaceJet_contDiff hH n)

include hH in
theorem spaceJet_hasDerivAt (n : ℕ) (a : Param) (t θ : ℝ) :
    HasDerivAt (fun s => spaceJet H n (a,(t,s))) (spaceJet H (n+1) (a,(t,θ))) θ :=
  angularJet_hasDerivAt (fullAngular_contDiff hH) n (a,t) θ

include hH in
theorem planeJet_hasDerivAt (n : ℕ) (a : Param) (t θ : ℝ) :
    HasDerivAt (fun s => planeJet H n (a,(t,s))) (planeJet H (n+1) (a,(t,θ))) θ :=
  PlanarLift.projection.hasFDerivAt.comp_hasDerivAt θ (spaceJet_hasDerivAt hH n a t θ)

def pointSpaceJetCLM (p : Circle) (k : Fin 4) : Param →L[ℝ] Space :=
  ContinuousLinearMap.pi (fun i => (JetPerturbation.pointRealJetCLM p k).comp
    (ContinuousLinearMap.proj i))

def pointPlaneJetCLM (p : Circle) (k : Fin 4) : Param →L[ℝ] Plane :=
  PlanarLift.projection.comp (pointSpaceJetCLM p k)

theorem pointSpaceJetCLM_actual (p : Circle) (k : Fin 4) (a : Param) :
    pointSpaceJetCLM p k a =
      iteratedDeriv k.val (fun s => JetPerturbation.vectorEval a (p * Circle.exp s)) 0 := by
  rw [JetPerturbation.iteratedDeriv_vectorEval_angular]
  rfl

theorem pointSpaceJetCLM_exp (θ : ℝ) (k : Fin 4) (a : Param) :
    pointSpaceJetCLM (Circle.exp θ) k a =
      iteratedDeriv k.val (fun s => JetPerturbation.vectorEval a (Circle.exp s)) θ := by
  rw [pointSpaceJetCLM_actual]
  have he : (fun s => JetPerturbation.vectorEval a (Circle.exp θ * Circle.exp s)) =
      (fun s => JetPerturbation.vectorEval a (Circle.exp (θ+s))) := by
    funext s
    rw [Circle.exp_add]
  rw [he]
  have hs := congrFun (iteratedDeriv_comp_const_add k.val
    (fun s => JetPerturbation.vectorEval a (Circle.exp s)) θ) 0
  simpa only [add_zero] using! hs

include hH in
/-- Every actual jet through order three is affine in the actual fixed coefficients. -/
theorem spaceJet_eq (a : Param) (x : ℝ × ℝ) (k : Fin 4) :
    spaceJet H k.val (a,x) = baseJet H k.val x +
      beta x.1 • pointSpaceJetCLM (Circle.exp x.2) k a := by
  have hb : ContDiff ℝ ∞ (fun s => H (x.1, Circle.exp s)) :=
    (baseAngular_contDiff hH).comp (contDiff_const.prodMk contDiff_id)
  have he : ContDiff ℝ ∞ (fun s => JetPerturbation.vectorEval a (Circle.exp s)) :=
    evalAngular_contDiff.comp (contDiff_const.prodMk contDiff_id)
  change angularJet k.val (fullAngular H) ((a,x.1),x.2) =
    angularJet k.val (baseAngular H) (x.1,x.2) +
      beta x.1 • pointSpaceJetCLM (Circle.exp x.2) k a
  rw [angularJet_eq_iteratedDeriv (fullAngular_contDiff hH),
    angularJet_eq_iteratedDeriv (baseAngular_contDiff hH), pointSpaceJetCLM_exp]
  change iteratedDeriv k.val (fun s => H (x.1, Circle.exp s) +
    beta x.1 • JetPerturbation.vectorEval a (Circle.exp s)) x.2 = _
  rw [iteratedDeriv_fun_add (hb.of_le (by simp)).contDiffAt
    ((he.const_smul (beta x.1)).of_le (by simp)).contDiffAt,
    iteratedDeriv_fun_const_smul_field]
  rfl

include hH in
theorem planeJet_eq (a : Param) (x : ℝ × ℝ) (k : Fin 4) :
    planeJet H k.val (a,x) = PlanarLift.projection (baseJet H k.val x) +
      beta x.1 • pointPlaneJetCLM (Circle.exp x.2) k a := by
  rw [planeJet, spaceJet_eq hH]
  simp only [map_add, map_smul, pointPlaneJetCLM, ContinuousLinearMap.comp_apply]

def indexedPlaneJetCLM {n : ℕ} (nodes : Fin n → Circle) : Param →L[ℝ] JetData n :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.pi (fun k => pointPlaneJetCLM (nodes j) k))

theorem indexedPlaneJetCLM_surjective {n : ℕ} (nodes : Fin n → Circle)
    (hn : n ≤ 6) (hi : Injective nodes) : Surjective (indexedPlaneJetCLM nodes) := by
  intro v
  let w : Fin n → Fin 4 → Space := fun j k => ![v j k 0, v j k 1, 0]
  obtain ⟨a, ha⟩ := JetPerturbation.indexedVectorAngularJetCLM_surjective nodes hn hi w
  refine ⟨a, ?_⟩
  ext j k i
  have ht : pointSpaceJetCLM (nodes j) k a = w j k := congrFun (congrFun ha j) k
  change PlanarLift.projection (pointSpaceJetCLM (nodes j) k a) i = v j k i
  rw [ht]
  fin_cases i <;> rfl

/-- Simultaneous actual planar jets at all ordered nodes of one time slice. -/
def jets {n : ℕ} (H : Homotopy) (w : Param × AngleConfig n) : JetData n :=
  fun j k => planeJet H k.val (w.1,(w.2.1,w.2.2 j))

include hH in
theorem jets_contDiff {n : ℕ} : ContDiff ℝ ∞ (@jets n H) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro k
  exact (planeJet_contDiff hH k.val).comp
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd.snd)))

include hH in
/-- Exact parameter derivative of the entire actual planar jet frame. -/
theorem jets_parameter_hasFDerivAt {n : ℕ} (x : AngleConfig n) (a : Param) :
    HasFDerivAt (fun q => jets H (q,x))
      (beta x.1 • indexedPlaneJetCLM (fun j => Circle.exp (x.2 j))) a := by
  let b : JetData n := fun j k => PlanarLift.projection (baseJet H k.val (x.1,x.2 j))
  have he : (fun q => jets H (q,x)) =
      (fun q => b + beta x.1 • indexedPlaneJetCLM (fun j => Circle.exp (x.2 j)) q) := by
    funext q j k
    exact planeJet_eq hH q (x.1,x.2 j) k
  rw [he]
  simpa only [Pi.add_apply, Pi.smul_apply, zero_add] using!
    (hasFDerivAt_const b a).add
      ((indexedPlaneJetCLM (fun j => Circle.exp (x.2 j))).hasFDerivAt.const_smul (beta x.1))

include hH in
theorem jets_parameter_surjective {n : ℕ} (x : AngleConfig n) (a : Param)
    (ht : x.1 ∈ Ioo (0 : ℝ) 1) (hn : n ≤ 6)
    (hi : Injective (fun j => Circle.exp (x.2 j))) :
    Surjective (fderiv ℝ (fun q => jets H (q,x)) a) := by
  rw [(jets_parameter_hasFDerivAt hH x a).fderiv]
  intro y
  obtain ⟨q, hq⟩ := indexedPlaneJetCLM_surjective (fun j => Circle.exp (x.2 j)) hn hi
    ((beta x.1)⁻¹ • y)
  refine ⟨q, ?_⟩
  simp [hq, smul_smul, beta_ne_zero ht]

end KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieJets


