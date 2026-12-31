import KnotHolonomy.ProofExecution20261113.S4NativeSmoothRoundL2Core
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open scoped Topology
open Set Bundle Manifold Module Function Filter MeasureTheory
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4RoundL2Projection S4NativeRoundL2Quotient
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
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

namespace KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Hilbert

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B237:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ee41ca84ff78_B237_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B237" then
    IO.FS.withFile "B237_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

def quotientInnerProductSpace :
  ∀ {A : Type u} {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (e : A ≃ B),
    letI := e.normedAddCommGroup;
    InnerProductSpace ℂ A := by
  intro A B _ _ e
  letI := e.normedAddCommGroup
  let eAdd : A ≃+ B := e.addEquiv
  letI := eAdd.module ℂ
  let eLin : A ≃ₗ[ℂ] B := eAdd.linearEquiv ℂ
  exact InnerProductSpace.induced eLin

theorem quotientInnerProductSpace_value :
  ∀ {A : Type u} {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (e : A ≃ B),
    letI := e.normedAddCommGroup;
    letI := quotientInnerProductSpace e;
    ∀ x y : A, inner ℂ x y = inner ℂ (e x) (e y) := by
  intro A B _ _ e
  letI := e.normedAddCommGroup
  letI := quotientInnerProductSpace e
  change ∀ x y : A, inner ℂ x y = inner ℂ (e x) (e y)
  intro x y
  rfl

run_cmd recordBoundary "EXACT_HERMITIAN_TRANSPORT_END"


private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev RoundL2 (n : ℕ) := Lp (Coordinates n) 2 S4RoundVolume.roundVolume
private abbrev μ := S4RoundVolume.roundVolume

section ChiralHilbert

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]

private theorem native_quotient_hilbert (n : ℕ)
    (R : Submodule ℂ (RoundL2 n))
    (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (J : (p : S4) → Coordinates n →ₗ[ℂ] V p)
    (e : Quotient (roundL2SectionSetoid V) ≃ R)
    (hClosed : IsClosed (R : Set (RoundL2 n)))
    (hLeft : ∀ (p : S4) (z : V p), J p (I p z) = z)
    (hForward : ∀ s : RoundL2Raw V,
      (fun p : S4 => (e (Quotient.mk (roundL2SectionSetoid V) s)).1 p) =ᵐ[μ]
        (fun p : S4 => I p (s.1 p)))
    (hInverse : ∀ f : R, ∃ s : RoundL2Raw V,
      e.symm f = Quotient.mk (roundL2SectionSetoid V) s ∧
      ∀ p : S4, s.1 p = J p (f.1 p))
    (hInner : ∀ s t : RoundL2Raw V,
      inner ℂ (e (Quotient.mk (roundL2SectionSetoid V) s)).1
          (e (Quotient.mk (roundL2SectionSetoid V) t)).1 =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ)
    (hNorm : ∀ s : RoundL2Raw V,
      ‖(e (Quotient.mk (roundL2SectionSetoid V) s)).1‖ ^ 2 =
        ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ)
    (hDense : Dense {x : R | ∃ s : RoundL2Raw V,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (s.1 p)) ∧
      e (Quotient.mk (roundL2SectionSetoid V) s) = x}) :
    let H := Quotient (roundL2SectionSetoid V)
    letI := e.normedAddCommGroup
    letI : TopologicalSpace H := e.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI := quotientInnerProductSpace e
    CompleteSpace H ∧
    (∃ r : RoundL2Raw V, Quotient.mk (roundL2SectionSetoid V) r = (0 : H) ∧
      ∀ᵐ p ∂μ, r.1 p = 0) ∧
    (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      Quotient.mk (roundL2SectionSetoid V) r =
        Quotient.mk (roundL2SectionSetoid V) s + Quotient.mk (roundL2SectionSetoid V) t ∧
      ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) ∧
    (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
      Quotient.mk (roundL2SectionSetoid V) r = a • Quotient.mk (roundL2SectionSetoid V) s ∧
      ∀ᵐ p ∂μ, r.1 p = a • s.1 p) ∧
    (∀ s t : RoundL2Raw V,
      inner ℂ (Quotient.mk (roundL2SectionSetoid V) s) (Quotient.mk (roundL2SectionSetoid V) t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
    (∀ s : RoundL2Raw V,
      ‖(Quotient.mk (roundL2SectionSetoid V) s)‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
    Dense {x : H | ∃ s : RoundL2Raw V,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (s.1 p)) ∧
      Quotient.mk (roundL2SectionSetoid V) s = x} := by
  let H := Quotient (roundL2SectionSetoid V)
  letI := e.normedAddCommGroup
  letI : TopologicalSpace H := e.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace e
  letI : CompleteSpace R := hClosed.isComplete.completeSpace_coe
  let cls : RoundL2Raw V → H := Quotient.mk (roundL2SectionSetoid V)
  let eAdd : H ≃+ R := e.addEquiv
  let eLin : H ≃ₗ[ℂ] R := eAdd.linearEquiv ℂ
  let eIso : H ≃ᵢ R := ⟨e, isometry_iff_dist_eq.mpr (fun _ _ => rfl)⟩
  have hZero : e (0 : H) = (0 : R) := eAdd.map_zero
  have hAdd (x y : H) : e (x + y) = e x + e y := eAdd.map_add x y
  have hSmul (a : ℂ) (x : H) : e (a • x) = a • e x := eLin.map_smul a x
  have hRep (x : H) : ∃ r : RoundL2Raw V, cls r = x ∧
      ∀ p : S4, r.1 p = J p ((e x).1 p) := by
    obtain ⟨r, hr, hval⟩ := hInverse (e x)
    exact ⟨r, hr.symm.trans (e.symm_apply_apply x), hval⟩
  refine ⟨eIso.completeSpace, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hval⟩ := hRep (0 : H)
    refine ⟨r, hr, ?_⟩
    have hp0 : (fun p : S4 => (e (0 : H)).1 p) =ᵐ[μ]
        (fun _ : S4 => (0 : Coordinates n)) := by
      rw [hZero]
      exact Lp.coeFn_zero (Coordinates n) 2 μ
    filter_upwards [hp0] with p hp
    change (e (0 : H)).1 p = 0 at hp
    rw [hval p, hp, map_zero]
  · intro s t
    obtain ⟨r, hr, hval⟩ := hRep (cls s + cls t)
    refine ⟨r, hr, ?_⟩
    have hpAdd : (fun p : S4 => (e (cls s + cls t)).1 p) =ᵐ[μ]
        (fun p : S4 => (e (cls s)).1 p + (e (cls t)).1 p) := by
      rw [hAdd]
      exact Lp.coeFn_add (e (cls s)).1 (e (cls t)).1
    filter_upwards [hpAdd, hForward s, hForward t] with p hp hs ht
    change (e (cls s + cls t)).1 p = (e (cls s)).1 p + (e (cls t)).1 p at hp
    change (e (cls s)).1 p = I p (s.1 p) at hs
    change (e (cls t)).1 p = I p (t.1 p) at ht
    rw [hval p, hp, hs, ht]
    simp only [map_add, hLeft]
  · intro a s
    obtain ⟨r, hr, hval⟩ := hRep (a • cls s)
    refine ⟨r, hr, ?_⟩
    have hpSmul : (fun p : S4 => (e (a • cls s)).1 p) =ᵐ[μ]
        (fun p : S4 => a • (e (cls s)).1 p) := by
      rw [hSmul]
      exact Lp.coeFn_smul a (e (cls s)).1
    filter_upwards [hpSmul, hForward s] with p hp hs
    change (e (a • cls s)).1 p = a • (e (cls s)).1 p at hp
    change (e (cls s)).1 p = I p (s.1 p) at hs
    rw [hval p, hp, hs, map_smul, hLeft]
  · intro s t
    calc
      inner ℂ (cls s) (cls t) = inner ℂ (e (cls s)) (e (cls t)) :=
        quotientInnerProductSpace_value e (cls s) (cls t)
      _ = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ := hInner s t
  · intro s
    change ‖(e (cls s)).1‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ
    exact hNorm s
  · have hContinuous : Continuous (e.symm : R → H) := by
      simpa only [] using! eIso.symm.continuous
    apply e.symm.surjective.denseRange.dense_of_mapsTo hContinuous hDense
    intro y hy
    obtain ⟨s, hs, hcls⟩ := hy
    refine ⟨s, hs, ?_⟩
    change cls s = e.symm y
    rw [← hcls, e.symm_apply_apply]

end ChiralHilbert

run_cmd recordBoundary "COMPLETE_TRANSPORT_AND_NATIVE_REPRESENTATIVES_END"

theorem exists_native_roundL2_hilbert :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∃ n : ℕ,
    let model := EuclideanSpace ℂ (Fin n);
    ∃ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] model)
      (Jplus : (p : S4) → model →ₗ[ℂ] TwistedPlus E p)
      (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] model)
      (Jminus : (p : S4) → model →ₗ[ℂ] TwistedMinus E p)
      (Pplus Pminus : S4 → model →L[ℂ] model)
      (cPlus : Continuous Pplus)
      (bPlus : ∀ (p : S4) (y : model), ‖Pplus p y‖ ≤ ‖y‖)
      (cMinus : Continuous Pminus)
      (bMinus : ∀ (p : S4) (y : model), ‖Pminus p y‖ ≤ ‖y‖),
      let Qplus := roundL2FieldOperator n Pplus cPlus bPlus;
      let Qminus := roundL2FieldOperator n Pminus cMinus bMinus;
      let Rplus := LinearMap.range Qplus.toLinearMap;
      let Rminus := LinearMap.range Qminus.toLinearMap;
      ∃ (eplus : Quotient (roundL2SectionSetoid (TwistedPlus E)) ≃ Rplus)
        (eminus : Quotient (roundL2SectionSetoid (TwistedMinus E)) ≃ Rminus),
      IsClosed (Rplus : Set (Lp model 2 S4RoundVolume.roundVolume)) ∧
      (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) ∧
      (∀ (p : S4) (y : model), Pplus p y = Iplus p (Jplus p y)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => Iplus q.proj q.snd) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jplus y.1 y.2)) ∧
      (∀ s : RoundL2Raw (TwistedPlus E),
        (fun p : S4 => (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
          (fun p : S4 => Iplus p (s.1 p))) ∧
      (∀ f : Rplus, ∃ s : RoundL2Raw (TwistedPlus E),
        eplus.symm f = Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s ∧
        ∀ p : S4, s.1 p = Jplus p (f.1 p)) ∧
      (∀ (s t : RoundL2Raw (TwistedPlus E)),
        inner ℂ (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1
          (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) t)).1 =
            ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
      (∀ s : RoundL2Raw (TwistedPlus E),
        ‖(eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1‖ ^ 2 =
          ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
      IsClosed (Rminus : Set (Lp model 2 S4RoundVolume.roundVolume)) ∧
      (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) ∧
      (∀ (p : S4) (y : model), Pminus p y = Iminus p (Jminus p y)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => Iminus q.proj q.snd) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jminus y.1 y.2)) ∧
      (∀ s : RoundL2Raw (TwistedMinus E),
        (fun p : S4 => (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
          (fun p : S4 => Iminus p (s.1 p))) ∧
      (∀ f : Rminus, ∃ s : RoundL2Raw (TwistedMinus E),
        eminus.symm f = Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s ∧
        ∀ p : S4, s.1 p = Jminus p (f.1 p)) ∧
      (∀ (s t : RoundL2Raw (TwistedMinus E)),
        inner ℂ (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1
          (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) t)).1 =
            ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
      (∀ s : RoundL2Raw (TwistedMinus E),
        ‖(eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1‖ ^ 2 =
          ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
      Dense {x : Rplus | ∃ s : RoundL2Raw (TwistedPlus E),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (s.1 p)) ∧
        eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s) = x} ∧
      Dense {x : Rminus | ∃ s : RoundL2Raw (TwistedMinus E),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (s.1 p)) ∧
        eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s) = x} ∧
      (let H := Quotient (roundL2SectionSetoid (TwistedPlus E));
       letI := eplus.normedAddCommGroup;
       letI : TopologicalSpace H := (eplus.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
       letI := quotientInnerProductSpace eplus;
       CompleteSpace H ∧
       (∃ r : RoundL2Raw (TwistedPlus E),
         Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) r = (0 : H) ∧
         ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = 0) ∧
       (∀ s t : RoundL2Raw (TwistedPlus E),
         ∃ r : RoundL2Raw (TwistedPlus E),
           Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) r = Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s + Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) t ∧
           ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = s.1 p + t.1 p) ∧
       (∀ (a : ℂ) (s : RoundL2Raw (TwistedPlus E)),
         ∃ r : RoundL2Raw (TwistedPlus E),
           Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) r = a • Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s ∧
           ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = a • s.1 p) ∧
       (∀ s t : RoundL2Raw (TwistedPlus E),
         inner ℂ (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s) (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) t) =
           ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
       (∀ s : RoundL2Raw (TwistedPlus E),
         ‖(Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
       Dense {x : H | ∃ s : RoundL2Raw (TwistedPlus E),
         ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
           (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (s.1 p)) ∧
         Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s = x}) ∧
      (let H := Quotient (roundL2SectionSetoid (TwistedMinus E));
       letI := eminus.normedAddCommGroup;
       letI : TopologicalSpace H := (eminus.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
       letI := quotientInnerProductSpace eminus;
       CompleteSpace H ∧
       (∃ r : RoundL2Raw (TwistedMinus E),
         Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) r = (0 : H) ∧
         ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = 0) ∧
       (∀ s t : RoundL2Raw (TwistedMinus E),
         ∃ r : RoundL2Raw (TwistedMinus E),
           Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) r = Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s + Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) t ∧
           ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = s.1 p + t.1 p) ∧
       (∀ (a : ℂ) (s : RoundL2Raw (TwistedMinus E)),
         ∃ r : RoundL2Raw (TwistedMinus E),
           Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) r = a • Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s ∧
           ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = a • s.1 p) ∧
       (∀ s t : RoundL2Raw (TwistedMinus E),
         inner ℂ (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s) (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) t) =
           ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
       (∀ s : RoundL2Raw (TwistedMinus E),
         ‖(Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
       Dense {x : H | ∃ s : RoundL2Raw (TwistedMinus E),
         ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
           (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (s.1 p)) ∧
         Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s = x}) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  obtain ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
      eplus, eminus, hCp, hLp, hVp, hSmIp, hSmJp, hFp, hIp, hInnp, hNp,
      hCm, hLm, hVm, hSmIm, hSmJm, hFm, hIm, hInnm, hNm, hDensePlus, hDenseMinus⟩ :=
    S4NativeSmoothRoundL2Core.exists_native_smooth_roundL2_core E
  have hHilbertPlus := native_quotient_hilbert (V := TwistedPlus E) n _ Iplus Jplus eplus
    hCp hLp hFp hIp hInnp hNp (by exact hDensePlus)
  have hHilbertMinus := native_quotient_hilbert (V := TwistedMinus E) n _ Iminus Jminus eminus
    hCm hLm hFm hIm hInnm hNm (by exact hDenseMinus)
  exact ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLp, hVp, hSmIp, hSmJp, hFp, hIp, hInnp, hNp,
    hCm, hLm, hVm, hSmIm, hSmJm, hFm, hIm, hInnm, hNm, hDensePlus, hDenseMinus,
    hHilbertPlus, hHilbertMinus⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Hilbert
