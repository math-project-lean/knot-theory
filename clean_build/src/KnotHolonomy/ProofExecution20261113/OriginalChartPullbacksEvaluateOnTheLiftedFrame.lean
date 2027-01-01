import NativeSites036
import TwistedMatrix
import ActualJacobian
import SaturatedSets
import K036RetainedPhysical
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043SourceIncomingCanonicalReadPrefix
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential P039OriginalChannelDensity P043ChannelMeasureTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalChartPullbacksEvaluateOnTheLiftedFrame

universe u

/- Restrict a pullback to the six ordered pairs of the lifted frame.
   The complexification is undone only after evaluating the two-form. -/
set_option maxHeartbeats 600000 in
private theorem readPairs
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (β : V [⋀^Fin 2]→L[ℝ] ℝ)
    (L : Model 4 →L[ℝ] V)
    (E : Fin 4 → V) (e : Fin 4 → Model 4)
    (h : ∀ a, L (e a) = E a)
    (A : Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    (ha : A = (Complex.ofRealCLM.compContinuousAlternatingMap β).compContinuousLinearMap L) :
    (WithLp.toLp 2 (fun j => (A ![e (pairFirst j), e (pairSecond j)]).re) :
        EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 (fun j => β ![E (pairFirst j), E (pairSecond j)]) := by
  subst A
  apply congrArg (WithLp.toLp 2)
  funext j
  let a := pairFirst j
  let b := pairSecond j
  have hp : L ∘ ![e a, e b] = ![E a, E b] := by
    funext k
    fin_cases k
    · exact h a
    · exact h b
  change β (L ∘ ![e a, e b]) = β ![E a, E b]
  rw [hp]

/- The exterior derivative is evaluated on ordered triples.
   Applying the linear map after the omission retains that order. -/
set_option maxHeartbeats 600000 in
private theorem readTriples
    (L : Model 4 →L[ℝ] Model 4)
    (E e : Fin 4 → Model 4)
    (h : ∀ a, L (e a) = E a)
    (B C : Model 4 [⋀^Fin 3]→L[ℝ] ℂ)
    (hb : B = C.compContinuousLinearMap L) :
    (∑ a : Fin 4, ‖B (a.removeNth e)‖ ^ 2) =
      ∑ a : Fin 4, ‖C (a.removeNth E)‖ ^ 2 := by
  subst B
  apply Finset.sum_congr rfl
  intro a _
  have ht : L ∘ a.removeNth e = a.removeNth E := by
    funext j
    exact h (a.succAbove j)
  change ‖C (L ∘ a.removeNth e)‖ ^ 2 = ‖C (a.removeNth E)‖ ^ 2
  rw [ht]

/- Compute the ordinary derivative of a chart reading on every model
   vector. The two tangent-space identifications are at different points. -/
set_option maxHeartbeats 700000 in
private theorem chartDerivative
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P]
    (f : Model 4 → P) (z : Model 4)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z)
    (v : Model 4) :
    let c := chartAt (Model 4) (f z)
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    fderiv ℝ (c ∘ f) z v =
      (mfderiv (𝓡 4) (𝓡 4) c (f z) (J v) : Model 4) := by
  intro c J
  have hc : MDifferentiableAt (𝓡 4) (𝓡 4) c (f z) :=
    mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas (f z))
      (ChartedSpace.mem_chart_source (f z))
  have hd := mfderiv_comp z hc (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  exact DFunLike.congr_fun hd ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)

set_option maxHeartbeats 1200000 in

theorem chartPullbacksEvaluateOnTheLiftedFrame :
  ∀ {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P]
    (β : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (f : Model 4 → P) (z : Model 4) (q : P)
    (E : Fin 4 → TangentSpace (𝓡 4) q) (e : Fin 4 → Model 4)
    (A : Model 4 [⋀^Fin 2]→L[ℝ] ℂ) (B : Model 4 [⋀^Fin 3]→L[ℝ] ℂ),
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β p)
    let c := chartAt (Model 4) q
    let ψ := c ∘ f
    let b := SC01.nativeCoordinate (𝓡 4) 2 α q
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E j) : Model 4)
    f z = q →
    (∀ a, @Eq (TangentSpace (𝓡 4) q) (J (e a)) (E a)) →
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z →
    A = (α (f z)).compContinuousLinearMap J →
    B = (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) →
    (WithLp.toLp 2 (fun j => (A ![e (pairFirst j), e (pairSecond j)]).re) :
        EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 (fun j => β q ![E (pairFirst j), E (pairSecond j)]) ∧
    (∑ a : Fin 4, ‖B (a.removeNth e)‖ ^ 2) =
      ∑ a : Fin 4, ‖extDeriv b (c q) (a.removeNth U)‖ ^ 2 := by
  intro P _ _ _ β f z q E e A B α c ψ b J U hq
  subst q
  intro hE hf ha hb
  refine ⟨readPairs (β (f z)) J E e hE A ha, ?_⟩
  have hu : ∀ a, fderiv ℝ ψ z (e a) = U a := by
    intro a
    have h := chartDerivative f z hf (e a)
    change fderiv ℝ ψ z (e a) =
      (mfderiv (𝓡 4) (𝓡 4) c (f z) (J (e a)) : Model 4) at h
    rw [hE a] at h
    exact h
  exact readTriples (fderiv ℝ ψ z) U e hu B (extDeriv b (c (f z))) hb

private theorem checkedExpected :
  ∀ {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P]
    (β : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (f : Model 4 → P) (z : Model 4) (q : P)
    (E : Fin 4 → TangentSpace (𝓡 4) q) (e : Fin 4 → Model 4)
    (A : Model 4 [⋀^Fin 2]→L[ℝ] ℂ) (B : Model 4 [⋀^Fin 3]→L[ℝ] ℂ),
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β p)
    let c := chartAt (Model 4) q
    let ψ := c ∘ f
    let b := SC01.nativeCoordinate (𝓡 4) 2 α q
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E j) : Model 4)
    f z = q →
    (∀ a, @Eq (TangentSpace (𝓡 4) q) (J (e a)) (E a)) →
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z →
    A = (α (f z)).compContinuousLinearMap J →
    B = (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) →
    (WithLp.toLp 2 (fun j => (A ![e (pairFirst j), e (pairSecond j)]).re) :
        EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 (fun j => β q ![E (pairFirst j), E (pairSecond j)]) ∧
    (∑ a : Fin 4, ‖B (a.removeNth e)‖ ^ 2) =
      ∑ a : Fin 4, ‖extDeriv b (c q) (a.removeNth U)‖ ^ 2 := chartPullbacksEvaluateOnTheLiftedFrame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalChartPullbacksEvaluateOnTheLiftedFrame
