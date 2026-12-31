import KnotHolonomy.ProofExecution20261113.S4NativeSpinLift
import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4GrassmannConnection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalSpinRotationCovariant

open Set Function Manifold Bundle KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff Bundle

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B564:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a1a78155dc80_B564_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B564" then
    IO.FS.withFile "B564_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4NativeSpinBundles.S4
private abbrev FiberModel := S4NativeSpinBundles.H2
private abbrev Ambient := S4NativeSpinBundles.H4
private abbrev SpinMatrix := S4NativeSpinBundles.Mat4
private abbrev rotate := RoundS4CyclicGeometry.sphereRotate
private abbrev spin := S4AmbientClifford.U

private theorem rotate_cancel (θ : ℝ) (x : Sphere) :
    rotate θ (rotate (-θ) x) = x := by
  calc
    rotate θ (rotate (-θ) x) = rotate (θ + -θ) x :=
      RoundS4CyclicGeometry.sphereRotate_add θ (-θ) x
    _ = x := by
      rw [add_neg_cancel]
      exact RoundS4CyclicGeometry.sphereRotate_zero x

private theorem rotate_cancel_reverse (θ : ℝ) (x : Sphere) :
    rotate (-θ) (rotate θ x) = x := by
  calc
    rotate (-θ) (rotate θ x) = rotate (-θ + θ) x :=
      RoundS4CyclicGeometry.sphereRotate_add (-θ) θ x
    _ = x := by
      rw [neg_add_cancel]
      exact RoundS4CyclicGeometry.sphereRotate_zero x

private theorem totalSpace_mk_cast {F B : Type*} {V : B → Type*}
    (q : Bundle.TotalSpace F V) (x : B) (h : q.proj = x) :
    Bundle.TotalSpace.mk' F x (h ▸ q.snd) = q := by
  cases q
  cases h
  rfl

private def actionLinear (A : SpinMatrix) : Ambient →ₗ[ℝ] Ambient where
  toFun := S4GrassmannConnection.act A
  map_add' x y := by
    ext i
    simp [S4GrassmannConnection.act, Matrix.mulVec_add]
  map_smul' r x := by
    ext i
    simp [S4GrassmannConnection.act, Matrix.mulVec_smul]

private def action (A : SpinMatrix) : Ambient →L[ℝ] Ambient :=
  (actionLinear A).toContinuousLinearMap

private theorem action_mul (A B : SpinMatrix) (x : Ambient) :
    S4GrassmannConnection.act (A * B) x =
      S4GrassmannConnection.act A (S4GrassmannConnection.act B x) := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_mulVec]

private theorem form_intertwines (θ : ℝ) (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    S4GrassmannConnection.connectionForm (rotate θ p)
        (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) * spin θ =
      spin θ * S4GrassmannConnection.connectionForm p v := by
  have hInv := S4AmbientClifford.spin_rotation.2.2.1 (-θ)
  simp only [neg_neg] at hInv
  have hCliff :
      S4NativeClifford.nativeClifford (rotate θ p)
          (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) * spin θ =
        spin θ * S4NativeClifford.nativeClifford p v := by
    rw [← S4NativeClifford.native_clifford_contract.2.2 θ p v,
      Matrix.mul_assoc, hInv, Matrix.mul_one]
  simp only [S4GrassmannConnection.connectionForm, smul_mul_assoc, mul_smul_comm, hCliff]

private theorem ambient_connection_rotates (θ : ℝ) (ψ φ : Sphere → Ambient)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, Ambient) ∞ ψ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, Ambient) ∞ φ)
    (hrot : ∀ p, φ (rotate θ p) = S4GrassmannConnection.act (spin θ) (ψ p))
    (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    S4GrassmannConnection.covariant (rotate θ p)
        (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) φ =
      S4GrassmannConnection.act (spin θ) (S4GrassmannConnection.covariant p v ψ) := by
  let L := action (spin θ)
  have hfun : φ ∘ rotate θ = L ∘ ψ := funext hrot
  have hR := (RoundS4CyclicGeometry.sphereRotate_smooth θ).mdifferentiableAt
    (x := p) (by simp)
  have hφAt := hφ.mdifferentiableAt (x := rotate θ p) (by simp)
  have hψAt := hψ.mdifferentiableAt (x := p) (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) L (ψ p) :=
    (L.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ L).mdifferentiableAt
      (by simp)
  have hleft := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓡 4) p hφAt hR v
  have hright := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓘(ℝ, Ambient)) p hL hψAt v
  rw [hfun] at hleft
  have hderiv :
      mvfderiv (𝓡 4) φ (rotate θ p) (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) =
        L (mvfderiv (𝓡 4) ψ p v) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hright
    exact hleft.symm.trans hright
  change mvfderiv (𝓡 4) φ (rotate θ p) (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) +
    S4GrassmannConnection.act
      (S4GrassmannConnection.connectionForm (rotate θ p)
        (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v)) (φ (rotate θ p)) =
    L (mvfderiv (𝓡 4) ψ p v + S4GrassmannConnection.act
      (S4GrassmannConnection.connectionForm p v) (ψ p))
  rw [hderiv, hrot p, map_add]
  change _ + S4GrassmannConnection.act
    (S4GrassmannConnection.connectionForm (rotate θ p)
      (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v))
    (S4GrassmannConnection.act (spin θ) (ψ p)) =
    _ + S4GrassmannConnection.act (spin θ) (S4GrassmannConnection.act
      (S4GrassmannConnection.connectionForm p v) (ψ p))
  simp only [← action_mul, form_intertwines]

run_cmd recordBoundary "AMBIENT_GRASSMANN_ROTATION"

set_option maxHeartbeats 300000 in
private theorem plus_connection_agrees_in_ambient
    (a : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativePlus)
    (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    (S4NativeSpinCovariantDerivative.spinConnectionPlus (fun x => a x) p v : Ambient) =
      S4GrassmannConnection.covariant p v (fun x => (a x : Ambient)) :=
  S4NativeSpinCovariantDerivative.native_spin_local_agreement.1
    (fun x => a x) p (a.contMDiff.mdifferentiableAt (by simp)) v

set_option maxHeartbeats 300000 in
private theorem plus_connection_intertwines (θ : ℝ)
    (s t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativePlus)
    (hLift : ∀ p : Sphere, t (rotate θ p) = S4NativeSpinLift.liftPlus θ p (s p))
    (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    S4NativeSpinCovariantDerivative.spinConnectionPlus (fun x => t x) (rotate θ p)
        (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) =
      S4NativeSpinLift.liftPlus θ p (S4NativeSpinCovariantDerivative.spinConnectionPlus (fun x => s x) p v) := by
  apply Subtype.ext
  change (S4NativeSpinCovariantDerivative.spinConnectionPlus (fun x => t x) (rotate θ p)
    (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) : Ambient) =
    S4GrassmannConnection.act (spin θ)
      (S4NativeSpinCovariantDerivative.spinConnectionPlus (fun x => s x) p v : Ambient)
  have hval (x : Sphere) :
      (t (rotate θ x) : Ambient) = S4GrassmannConnection.act (spin θ) (s x : Ambient) :=
    congrArg (fun z : S4NativeSpinBundles.NativePlus (rotate θ x) => (z : Ambient)) (hLift x)
  have hrot := ambient_connection_rotates θ (fun x => (s x : Ambient)) (fun x => (t x : Ambient))
    (S4NativeSpinConnection.native_ambient_smooth.1 s)
    (S4NativeSpinConnection.native_ambient_smooth.1 t) hval p v
  exact (plus_connection_agrees_in_ambient t (rotate θ p)
    (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v)).trans
      (hrot.trans (congrArg (S4GrassmannConnection.act (spin θ))
        (plus_connection_agrees_in_ambient s p v).symm))

run_cmd recordBoundary "NATIVE_PLUS_CONNECTION_HELPER"

set_option maxHeartbeats 300000 in
private theorem minus_connection_agrees_in_ambient
    (a : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativeMinus)
    (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    (S4NativeSpinCovariantDerivative.spinConnectionMinus (fun x => a x) p v : Ambient) =
      S4GrassmannConnection.covariant p v (fun x => (a x : Ambient)) :=
  S4NativeSpinCovariantDerivative.native_spin_local_agreement.2
    (fun x => a x) p (a.contMDiff.mdifferentiableAt (by simp)) v

set_option maxHeartbeats 300000 in
private theorem minus_connection_intertwines (θ : ℝ)
    (s t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativeMinus)
    (hLift : ∀ p : Sphere, t (rotate θ p) = S4NativeSpinLift.liftMinus θ p (s p))
    (p : Sphere) (v : TangentSpace (𝓡 4) p) :
    S4NativeSpinCovariantDerivative.spinConnectionMinus (fun x => t x) (rotate θ p)
        (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) =
      S4NativeSpinLift.liftMinus θ p (S4NativeSpinCovariantDerivative.spinConnectionMinus (fun x => s x) p v) := by
  apply Subtype.ext
  change (S4NativeSpinCovariantDerivative.spinConnectionMinus (fun x => t x) (rotate θ p)
    (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v) : Ambient) =
    S4GrassmannConnection.act (spin θ)
      (S4NativeSpinCovariantDerivative.spinConnectionMinus (fun x => s x) p v : Ambient)
  have hval (x : Sphere) :
      (t (rotate θ x) : Ambient) = S4GrassmannConnection.act (spin θ) (s x : Ambient) :=
    congrArg (fun z : S4NativeSpinBundles.NativeMinus (rotate θ x) => (z : Ambient)) (hLift x)
  have hrot := ambient_connection_rotates θ (fun x => (s x : Ambient)) (fun x => (t x : Ambient))
    (S4NativeSpinConnection.native_ambient_smooth.2 s)
    (S4NativeSpinConnection.native_ambient_smooth.2 t) hval p v
  exact (minus_connection_agrees_in_ambient t (rotate θ p)
    (mfderiv (𝓡 4) (𝓡 4) (rotate θ) p v)).trans
      (hrot.trans (congrArg (S4GrassmannConnection.act (spin θ))
        (minus_connection_agrees_in_ambient s p v).symm))

run_cmd recordBoundary "NATIVE_MINUS_CONNECTION_HELPER"

set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
private theorem plus_rebase_total
    (f : Sphere → Bundle.TotalSpace FiberModel S4NativeSpinBundles.NativePlus)
    (hf : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ f)
    (hbase : ∀ x : Sphere, (f x).proj = x) :
    ∃ t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativePlus,
      ∀ x : Sphere, (t x : Ambient) = ((f x).snd : Ambient) := by
  let tFun (x : Sphere) : S4NativeSpinBundles.NativePlus x := hbase x ▸ (f x).snd
  have htotal : (fun x => Bundle.TotalSpace.mk' FiberModel x (tFun x)) = f :=
    funext fun x => totalSpace_mk_cast (f x) x (hbase x)
  let t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativePlus :=
    ⟨tFun, by rw [htotal]; exact hf⟩
  refine ⟨t, ?_⟩
  intro x
  exact congrArg (fun q : Bundle.TotalSpace FiberModel S4NativeSpinBundles.NativePlus =>
    (q.snd : Ambient)) (congrFun htotal x)

run_cmd recordBoundary "NATIVE_PLUS_REBASE_HELPER"

set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
private theorem plus_smooth_rotated_section (θ : ℝ)
    (s : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativePlus) :
    ∃ t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativePlus,
      ∀ p : Sphere, t (rotate θ p) = S4NativeSpinLift.liftPlus θ p (s p) := by
  let total (x : Sphere) : Bundle.TotalSpace FiberModel S4NativeSpinBundles.NativePlus :=
    S4NativeSpinLift.totalPlus θ
      (Bundle.TotalSpace.mk' FiberModel (rotate (-θ) x) (s (rotate (-θ) x)))
  have hbase (x : Sphere) : (total x).proj = x := rotate_cancel θ x
  have hSmooth : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ total :=
    (((S4NativeSpinLift.total_smooth θ).1).comp s.contMDiff).comp
      (RoundS4CyclicGeometry.sphereRotate_smooth (-θ))
  obtain ⟨t, hRepresentative⟩ := plus_rebase_total total hSmooth hbase
  have hLift (p : Sphere) : t (rotate θ p) = S4NativeSpinLift.liftPlus θ p (s p) := by
    apply Subtype.ext
    have hAmbient : ((total (rotate θ p)).snd : Ambient) =
        (S4NativeSpinLift.liftPlus θ p (s p) : Ambient) := by
      change S4NativeSpinBundles.act (spin θ) (s (rotate (-θ) (rotate θ p)) : Ambient) =
        S4NativeSpinBundles.act (spin θ) (s p : Ambient)
      exact congrArg (fun q : Sphere => S4NativeSpinBundles.act (spin θ) (s q : Ambient))
        (rotate_cancel_reverse θ p)
    exact (hRepresentative (rotate θ p)).trans hAmbient
  exact ⟨t, hLift⟩

run_cmd recordBoundary "NATIVE_PLUS_TRANSPORT_HELPER"

set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
private theorem minus_rebase_total
    (f : Sphere → Bundle.TotalSpace FiberModel S4NativeSpinBundles.NativeMinus)
    (hf : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ f)
    (hbase : ∀ x : Sphere, (f x).proj = x) :
    ∃ t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativeMinus,
      ∀ x : Sphere, (t x : Ambient) = ((f x).snd : Ambient) := by
  let tFun (x : Sphere) : S4NativeSpinBundles.NativeMinus x := hbase x ▸ (f x).snd
  have htotal : (fun x => Bundle.TotalSpace.mk' FiberModel x (tFun x)) = f :=
    funext fun x => totalSpace_mk_cast (f x) x (hbase x)
  let t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativeMinus :=
    ⟨tFun, by rw [htotal]; exact hf⟩
  refine ⟨t, ?_⟩
  intro x
  exact congrArg (fun q : Bundle.TotalSpace FiberModel S4NativeSpinBundles.NativeMinus =>
    (q.snd : Ambient)) (congrFun htotal x)

run_cmd recordBoundary "NATIVE_MINUS_REBASE_HELPER"

set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
private theorem minus_smooth_rotated_section (θ : ℝ)
    (s : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativeMinus) :
    ∃ t : ContMDiffSection (𝓡 4) FiberModel ∞ S4NativeSpinBundles.NativeMinus,
      ∀ p : Sphere, t (rotate θ p) = S4NativeSpinLift.liftMinus θ p (s p) := by
  let total (x : Sphere) : Bundle.TotalSpace FiberModel S4NativeSpinBundles.NativeMinus :=
    S4NativeSpinLift.totalMinus θ
      (Bundle.TotalSpace.mk' FiberModel (rotate (-θ) x) (s (rotate (-θ) x)))
  have hbase (x : Sphere) : (total x).proj = x := rotate_cancel θ x
  have hSmooth : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ total :=
    (((S4NativeSpinLift.total_smooth θ).2).comp s.contMDiff).comp
      (RoundS4CyclicGeometry.sphereRotate_smooth (-θ))
  obtain ⟨t, hRepresentative⟩ := minus_rebase_total total hSmooth hbase
  have hLift (p : Sphere) : t (rotate θ p) = S4NativeSpinLift.liftMinus θ p (s p) := by
    apply Subtype.ext
    have hAmbient : ((total (rotate θ p)).snd : Ambient) =
        (S4NativeSpinLift.liftMinus θ p (s p) : Ambient) := by
      change S4NativeSpinBundles.act (spin θ) (s (rotate (-θ) (rotate θ p)) : Ambient) =
        S4NativeSpinBundles.act (spin θ) (s p : Ambient)
      exact congrArg (fun q : Sphere => S4NativeSpinBundles.act (spin θ) (s q : Ambient))
        (rotate_cancel_reverse θ p)
    exact (hRepresentative (rotate θ p)).trans hAmbient
  exact ⟨t, hLift⟩

run_cmd recordBoundary "NATIVE_MINUS_TRANSPORT_HELPER"

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
theorem original_spin_rotation_preserves_native_plus_connection :
  let S4 := S4NativeSpinBundles.S4;
let H2 := S4NativeSpinBundles.H2;
let H := S4NativeSpinBundles.NativePlus;
∀ (θ : ℝ) (s : ContMDiffSection (𝓡 4) H2 ∞ H),
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let D := S4NativeSpinCovariantDerivative.spinConnectionPlus;
  ∃ t : ContMDiffSection (𝓡 4) H2 ∞ H,
    (∀ p : S4, t (R p) = S4NativeSpinLift.liftPlus θ p (s p)) ∧
    (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      D (fun x => t x) (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) =
        S4NativeSpinLift.liftPlus θ p (D (fun x => s x) p v)) := by
  intro S4 H2 H θ s R D
  obtain ⟨t, hLift⟩ := plus_smooth_rotated_section θ s
  refine ⟨t, hLift, ?_⟩
  exact plus_connection_intertwines θ s t hLift

run_cmd recordBoundary "NATIVE_PLUS_CONNECTION"

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
theorem original_spin_rotation_preserves_native_minus_connection :
  let S4 := S4NativeSpinBundles.S4;
let H2 := S4NativeSpinBundles.H2;
let H := S4NativeSpinBundles.NativeMinus;
∀ (θ : ℝ) (s : ContMDiffSection (𝓡 4) H2 ∞ H),
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let D := S4NativeSpinCovariantDerivative.spinConnectionMinus;
  ∃ t : ContMDiffSection (𝓡 4) H2 ∞ H,
    (∀ p : S4, t (R p) = S4NativeSpinLift.liftMinus θ p (s p)) ∧
    (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      D (fun x => t x) (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) =
        S4NativeSpinLift.liftMinus θ p (D (fun x => s x) p v)) := by
  intro S4 H2 H θ s R D
  obtain ⟨t, hLift⟩ := minus_smooth_rotated_section θ s
  refine ⟨t, hLift, ?_⟩
  exact minus_connection_intertwines θ s t hLift

run_cmd recordBoundary "NATIVE_MINUS_CONNECTION"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalSpinRotationCovariant
