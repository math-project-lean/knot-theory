import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

noncomputable section

open scoped _root_.Topology

set_option linter.ambiguousOpen false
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

namespace KnotHolonomy.ProofExecution20261113.S4ActualNativeDenseSmoothComplexGraphCore

universe u

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

private abbrev S4 := S4StereographicMetric.S4
private abbrev μ := S4RoundVolume.roundVolume

section NativeArithmetic

variable (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]

private abbrev SmoothSection (s : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p))

private abbrev SectionQuotient := Quotient (roundL2SectionSetoid V)
private abbrev sectionClass := Quotient.mk (roundL2SectionSetoid V)

variable [VectorBundle ℂ TensorModel V]

private theorem smooth_complex_smul (a : ℂ) (s : (p : S4) → V p)
    (hs : SmoothSection V s) : SmoothSection V (fun p => a • s p) := by
  intro p
  have hp := hs p
  rw [Bundle.contMDiffAt_section] at hp ⊢
  let e := trivializationAt TensorModel V p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel V p
  let L : TensorModel →L[ℝ] TensorModel :=
    (a • ContinuousLinearMap.id ℂ TensorModel).restrictScalars ℝ
  have hComp : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (fun q : S4 => a • (e ⟨q, s q⟩).2) p := by
    change ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞
      (L ∘ fun q : S4 => (e ⟨q, s q⟩).2) p
    have hL : ContDiff ℝ ∞ L := L.contDiff
    exact hL.contMDiff.contMDiffAt.comp p hp
  apply hComp.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with q hq
  exact (e.linear ℂ hq).2 a (s q)

run_cmd Lean.logInfo "B502_ACTUAL_TRIVIALIZATION_COMPLEX_SCALAR"

variable [∀ p, NormedSpace ℝ (V p)] [VectorBundle ℝ TensorModel V]
  [ContMDiffVectorBundle ∞ TensorModel V (𝓡 4)]

private theorem smooth_class_submodule
    [AddCommGroup (SectionQuotient V)] [Module ℂ (SectionQuotient V)]
    (measured : ∀ s : (p : S4) → V p, SmoothSection V s →
      ∃ r : RoundL2Raw V, ∀ p : S4, r.1 p = s p)
    (hZero : ∃ r : RoundL2Raw V, sectionClass V r = 0 ∧ ∀ᵐ p ∂μ, r.1 p = 0)
    (hAdd : ∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      sectionClass V r = sectionClass V s + sectionClass V t ∧
        ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p)
    (hSmul : ∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
      sectionClass V r = a • sectionClass V s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) :
    ∃ W : Submodule ℂ (SectionQuotient V),
      ∀ x : SectionQuotient V, x ∈ W ↔
        ∃ r : RoundL2Raw V, SmoothSection V r.1 ∧ x = sectionClass V r := by
  have hRepresentative (s : (p : S4) → V p) (hs : SmoothSection V s)
      (t : RoundL2Raw V) (ht : ∀ᵐ p ∂μ, t.1 p = s p) :
      ∃ r : RoundL2Raw V, SmoothSection V r.1 ∧ sectionClass V r = sectionClass V t := by
    obtain ⟨r, hr⟩ := measured s hs
    have hrFun : r.1 = s := funext hr
    refine ⟨r, hrFun.symm ▸ hs, Quotient.sound ((roundL2SectionSetoid_value V r t).2 ?_)⟩
    exact ht.mono fun p hp => (hr p).trans hp.symm
  let W : Submodule ℂ (SectionQuotient V) :=
    { carrier := {x | ∃ r : RoundL2Raw V, SmoothSection V r.1 ∧ x = sectionClass V r}
      zero_mem' := by
        obtain ⟨t, ht, htAE⟩ := hZero
        have hSmooth : SmoothSection V (fun _ => 0) := Bundle.contMDiff_zeroSection ℝ V
        obtain ⟨r, hr, hClass⟩ := hRepresentative (fun _ => 0) hSmooth t htAE
        exact ⟨r, hr, (hClass.trans ht).symm⟩
      add_mem' := by
        rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
        obtain ⟨u, hu, huAE⟩ := hAdd s t
        have hSmooth : SmoothSection V (fun p => s.1 p + t.1 p) := hs.add_section ht
        obtain ⟨r, hr, hClass⟩ := hRepresentative _ hSmooth u huAE
        exact ⟨r, hr, by rw [hClass, hu, hx, hy]⟩
      smul_mem' := by
        rintro a x ⟨s, hs, hx⟩
        obtain ⟨t, ht, htAE⟩ := hSmul a s
        have hSmooth : SmoothSection V (fun p => a • s.1 p) := smooth_complex_smul V a s.1 hs
        obtain ⟨r, hr, hClass⟩ := hRepresentative _ hSmooth t htAE
        exact ⟨r, hr, by rw [hClass, ht, hx]⟩ }
  exact ⟨W, fun _ => Iff.rfl⟩

end NativeArithmetic

run_cmd Lean.logInfo "B502_ACTUAL_SMOOTH_QUOTIENT_ARITHMETIC"

theorem original_same_native_dirac_graph_has_exact_dense_smooth_complex_submodule :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    let SP := Quotient (roundL2SectionSetoid VP);
    let SM := Quotient (roundL2SectionSetoid VM);
    let qP := Quotient.mk (roundL2SectionSetoid VP);
    let qM := Quotient.mk (roundL2SectionSetoid VM);
    let μ := S4RoundVolume.roundVolume;
    ∀ (gP : NormedAddCommGroup SP) (gM : NormedAddCommGroup SM),
      letI : NormedAddCommGroup SP := gP;
      letI : NormedAddCommGroup SM := gM;
      letI : TopologicalSpace SP := gP.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace SM := gM.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [NormedSpace ℂ SP] [NormedSpace ℂ SM],
      (∃ s : RoundL2Raw VP, qP s = (0 : SP) ∧ ∀ᵐ p ∂μ, s.1 p = 0) →
      (∃ s : RoundL2Raw VM, qM s = (0 : SM) ∧ ∀ᵐ p ∂μ, s.1 p = 0) →
      (∀ s t : RoundL2Raw VP, ∃ r : RoundL2Raw VP,
        qP r = qP s + qP t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
      (∀ s t : RoundL2Raw VM, ∃ r : RoundL2Raw VM,
        qM r = qM s + qM t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
      (∀ (a : ℂ) (s : RoundL2Raw VP), ∃ r : RoundL2Raw VP,
        qP r = a • qP s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
      (∀ (a : ℂ) (s : RoundL2Raw VM), ∃ r : RoundL2Raw VM,
        qM r = a • qM s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
      let H := WithLp 2 (SP × SM);
      let smoothP := fun s : RoundL2Raw VP =>
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p));
      let smoothM := fun s : RoundL2Raw VM =>
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p));
      let smoothReadout := fun x : H =>
        ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM), smoothP s ∧ smoothM t ∧
          WithLp.ofLp x = (qP s, qM t);
      ∀ (D : H →ₗ.[ℂ] H) (core : Set (H × H)),
        closure core = (D.graph : Set (H × H)) →
        (∀ z ∈ core, smoothReadout z.1) →
        ∃ S : Submodule ℂ D.graph, Dense (S : Set D.graph) ∧
          ∀ w : D.graph, w ∈ S ↔ smoothReadout (w : H × H).1 := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro hA hComplex
  dsimp only
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let SP := SectionQuotient VP
  let SM := SectionQuotient VM
  intro gP gM
  letI : NormedAddCommGroup SP := gP
  letI : NormedAddCommGroup SM := gM
  letI : TopologicalSpace SP := gP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ _ hZeroP hZeroM hAddP hAddM hSmulP hSmulM
  intro D core hClosure hCoreReadout
  let H := WithLp 2 (SP × SM)
  have hMeasured :=
    S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2 E A hA hComplex
  have hMeasuredP (s : (p : S4) → VP p) (hs : SmoothSection VP s) :
      ∃ r : RoundL2Raw VP, ∀ p : S4, r.1 p = s p := by
    obtain ⟨r, _, hr, _⟩ := hMeasured.1 s hs
    exact ⟨r, hr⟩
  have hMeasuredM (s : (p : S4) → VM p) (hs : SmoothSection VM s) :
      ∃ r : RoundL2Raw VM, ∀ p : S4, r.1 p = s p := by
    obtain ⟨r, _, hr, _⟩ := hMeasured.2 s hs
    exact ⟨r, hr⟩
  obtain ⟨WP, hWP⟩ := smooth_class_submodule VP hMeasuredP hZeroP hAddP hSmulP
  obtain ⟨WM, hWM⟩ := smooth_class_submodule VM hMeasuredM hZeroM hAddM hSmulM
  let W : Submodule ℂ H := (WP.prod WM).comap (WithLp.linearEquiv 2 ℂ (SP × SM)).toLinearMap
  let S : Submodule ℂ D.graph := W.comap ((LinearMap.fst ℂ H H).comp D.graph.subtype)
  have hMem (w : D.graph) : w ∈ S ↔
      ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM), SmoothSection VP s.1 ∧ SmoothSection VM t.1 ∧
        WithLp.ofLp (w : H × H).1 = (sectionClass VP s, sectionClass VM t) := by
    change ((WithLp.ofLp (w : H × H).1).1 ∈ WP ∧ (WithLp.ofLp (w : H × H).1).2 ∈ WM) ↔ _
    rw [hWP, hWM]
    constructor
    · rintro ⟨⟨s, hs, hS⟩, ⟨t, ht, hT⟩⟩
      exact ⟨s, t, hs, ht, Prod.ext hS hT⟩
    · rintro ⟨s, t, hs, ht, hPair⟩
      exact ⟨⟨s, hs, congrArg Prod.fst hPair⟩, ⟨t, ht, congrArg Prod.snd hPair⟩⟩
  have hCoreImage : core ⊆ Subtype.val '' (S : Set D.graph) := by
    intro z hz
    have hzGraph : z ∈ (D.graph : Set (H × H)) := by
      rw [← hClosure]
      exact subset_closure hz
    let w : D.graph := ⟨z, hzGraph⟩
    exact ⟨w, (hMem w).2 (hCoreReadout z hz), rfl⟩
  refine ⟨S, ?_, hMem⟩
  intro w
  apply closure_subtype.mpr
  apply closure_mono hCoreImage
  rw [hClosure]
  exact w.property

run_cmd Lean.logInfo "B502_ACTUAL_DENSE_SUBMODULE_OF_NATIVE_DIRAC_GRAPH"

end KnotHolonomy.ProofExecution20261113.S4ActualNativeDenseSmoothComplexGraphCore

run_cmd Lean.logInfo "B502_SOURCE_EOF"
