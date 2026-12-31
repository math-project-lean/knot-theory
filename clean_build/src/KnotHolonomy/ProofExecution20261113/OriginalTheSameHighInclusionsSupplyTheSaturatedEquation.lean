import KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences
import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
import KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
import KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 156000
set_option synthInstance.maxHeartbeats 5900000
set_option synthInstance.maxSize 7800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Pointwise ENNReal NNReal InnerProductSpace Bundle Classical
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows (NativePointRows)
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules (originalNativeSobolevSubmodule)

open OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private actual_hodge_at_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
open private fiberEndCommuting from
  KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow

open private the_actual_two_rows_determine_one_saturated_equation from KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameHighInclusionsSupplyTheSaturatedEquation

universe u

/-- All mixed Cartan brackets vanish as values in the original full
target. No smooth representatives or idealized end norms are used. -/
private theorem two_half_turn_null_inputs_have_zero_actual_bracket :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (hX : (X : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D m),
    let enc := fun x : X =>
      (⟨x.val, by rw [← show (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ
        A.val.val D 1 m from hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
      (B : X →L[ℝ] X →L[ℝ] Y),
    Function.Injective Aall →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →

    ∀ (j : T 0), (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
    ∀ P₁ : X →L[ℝ] X,
    (∀ (x : X) (U : T 1), PhysOne x U →
      (P₁ x = 0 ↔ ∀ᵐ q ∂μ,
        ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (U q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (U q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s))) →
    ∀ x y, P₁ x = 0 → P₁ y = 0 → B x y = 0 := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro ad basis T X hX enc PhysOne Y targetFrame Aall B hinj hpair j hj P₁ hP x y hx hy
  have hphys (x : X) : ∃ U : T 1, PhysOne x U := by
    let f := ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 m (enc x)
    let U : T 1 := fun q => pointTensorOfReadout E J g q 1 (f q)
    refine ⟨U, Eventually.of_forall ?_⟩
    intro q
    exact (unweighted_tensor_readout basis g U q).trans
      ((readout_pointTensor E J g q 1 (f q)).trans (one_smul ℝ _).symm)
  obtain ⟨U,hU⟩ := hphys x
  obtain ⟨V,hV⟩ := hphys y
  apply hinj
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hpair x y U V hU hV, (hP x U hU).mp hx, (hP y V hV).mp hy,
    hj, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 12)) 2 μ] with q hq hu hv hn h0
  obtain ⟨F, hF, hslot⟩ := hq
  obtain ⟨hrank, hnot, _⟩ :=
    every_commuting_adjoint_in_the_actual_rank_two_fiber_is_a_real_multiple_of_its_unit_axis
      S q (j q 0) hn
  let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
  have hzero (i k : TangentSpace (𝓡 4) q) (w : ASDAdjoint.Fiber E q)
      (hw : ∀ t, op w t = op (U q ![i]) (op (V q ![k]) t) -
        op (V q ![k]) (op (U q ![i]) t)) : w = 0 := by
    have he := fiberEndCommuting hrank (op (j q 0)).toLinearMap
      (op (U q ![i])).toLinearMap (op (V q ![k])).toLinearMap hnot
      (LinearMap.ext (hu i)) (LinearMap.ext (hv k))
    apply Subtype.ext
    change op w = (0 : E.Fiber q →L[ℂ] E.Fiber q)
    apply ContinuousLinearMap.ext
    intro t
    change op w t = 0
    rw [hw]
    exact sub_eq_zero.mpr (DFunLike.congr_fun he t)
  have hFzero : F = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hvv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    obtain ⟨s,t,hs,ht,he⟩ := hslot (v 0) (v 1)
    change F v = 0
    exact (congrArg F hvv).trans (he.trans (by rw [hzero (v 0) (v 1) s hs, hzero (v 1) (v 0) t ht,
      sub_zero, smul_zero]))
  have hstar : ASDGeometry.hodgeAt S.completion g q (0 :
      TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) = 0 := by
    let Z : ASDClosedGraph.TwoForm E := 0
    have hz : (0 : ℝ) • Z q = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      exact zero_smul ℝ (Z q v)
    have h := actual_hodge_at_smul S q 0 Z
    rw [hz, zero_smul] at h
    exact h
  have hr : (Aall (B x y)) q = 0 := by
    apply (targetFrame q).injective
    rw [map_zero, hF]
    change (WithLp.toLp 2 (0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
        ad g q basis ((1/2:ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
        NativePointRows) = 0
    have hsd : (1/2:ℝ) • (F + ASDGeometry.hodgeAt G g q F) = 0 := by
      rw [hFzero, hstar, add_zero]
      apply ContinuousAlternatingMap.ext
      intro v
      exact (smul_zero (1/2:ℝ) : (1/2:ℝ) • (0 : ASDAdjoint.Fiber E q) = 0)
    rw [hsd]
    change (WithLp.toLp 2 (0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
        ad g q basis 0) : NativePointRows) = 0
    exact congrArg (fun z => (WithLp.toLp 2 (0, z) : NativePointRows))
      (map_zero (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q basis))
  exact hr.trans h0.symm

/-- The inclusion used by the physical exponential equals the one used
by the graph. The two prior existential choices are not identified by fiat. -/
theorem the_same_two_literal_high_inclusions_supply_the_saturated_solution_equation :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)

    S.OriginalDomainGaugeAdmissionOutput →
    ∀ β : T 1,
    ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (hX : (X : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D m),
    let enc := fun x : X =>
      (⟨x.val, by rw [← show (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ
        A.val.val D 1 m from hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ (incl : X → S.Configuration),
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →

    ∀ incl₀ : X → S.Configuration,
    (∀ (x : X) (v : T 1),
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m φ (enc x) v →
      phys (incl₀ x) (β+v)) →
    let Sol := ASDClosedGraph.IsSolution E J S.atlas g μ A D m (fun _ => 1)
    (∀ x, Sol x → ∀ y, S.Equivalent x y → Sol y) →
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (L : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
      (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y) (Γ : X →L[ℝ] V),
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val, 0)) →
    (∀ x, q (L x) = -Γ x) → (∀ x, q (B x x) = 0) →
    let f := fun x : X => L x + (1/2:ℝ) • B x x
    (∀ x, Sol (incl x) ↔ (WithLp.ofLp (f x).val).2 = 0) →
    ∀ (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
    Function.Injective Aall →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →

    ∀ (j : T 0), (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
    ∀ P₁ : X →L[ℝ] X,
    (∀ (x : X) (U : T 1), PhysOne x U →
      (P₁ x = 0 ↔ ∀ᵐ q ∂μ,
        ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (U q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (U q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s))) →
    incl₀ = incl ∧ (∀ x, Sol (incl x) ↔ f x = σ (-Γ x)) ∧
      (∀ x y, S.Equivalent (incl x) (incl y) → f x = σ (-Γ x) → f y = σ (-Γ y)) ∧
      (∀ x y, P₁ x = 0 → P₁ y = 0 → B x y = 0) := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro ad basis T phys hadm β X hX enc PhysOne incl hi incl₀ hi₀ Sol hSat V Y L B q σ Γ
    hq hσ hL hB f hZ targetFrame Aall hinjA hpair j hj P₁ hP
  have hphys (x : X) : ∃ U : T 1, PhysOne x U := by
    let f := ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 m (enc x)
    let U : T 1 := fun q => pointTensorOfReadout E J g q 1 (f q)
    refine ⟨U, Eventually.of_forall ?_⟩
    intro q
    exact (unweighted_tensor_readout basis g U q).trans
      ((readout_pointTensor E J g q 1 (f q)).trans (one_smul ℝ _).symm)
  have he : incl₀ = incl := by
    funext x
    obtain ⟨U,hU⟩ := hphys x
    let v : T 1 := fun p => φ p • U p
    have hv : ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m φ
        (enc x) v := by
      filter_upwards [hU] with p hp
      rw [unweighted_tensor_readout basis g U p, one_smul] at hp
      rw [unweighted_tensor_readout basis g v p]
      change CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g p basis (φ p • U p) = _
      rw [map_smul, hp]
    apply hadm.configuration.faithful
    apply Lp.ext
    filter_upwards [hi₀ x v hv, hi x U hU] with p hp hp'
    rw [one_smul] at hp hp'
    exact hp.symm.trans hp'
  let secondProj : Y →L[ℝ] ASDDomains.JetSpace μ 2 (m-1) :=
    (WithLp.sndL 2 ℝ _ _).comp Y.subtypeL
  have hs (v : V) : q (σ v) = v := by
    apply Subtype.ext
    exact (hq (σ v)).trans (congrArg (fun z : ASDLinearization.TargetSpace μ m => (WithLp.ofLp z).1) (hσ v))
  have hπ (v : V) : secondProj (σ v) = 0 := by
    change (WithLp.ofLp (σ v).val).2 = 0
    exact congrArg (fun z : ASDLinearization.TargetSpace μ m => (WithLp.ofLp z).2) (hσ v)
  have hinj (y : Y) (hy : q y = 0) (hz : secondProj y = 0) : y = 0 := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext ((hq y).symm.trans (congrArg Subtype.val hy)) hz
  obtain ⟨hEq, hOrbit⟩ := the_actual_two_rows_determine_one_saturated_equation
    incl S.Equivalent Sol hSat L B q σ Γ secondProj hL hB hs hπ hinj hZ
  exact ⟨he, hEq, hOrbit, two_half_turn_null_inputs_have_zero_actual_bracket
    S X hX Y targetFrame Aall B hinjA hpair j hj P₁ hP⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)

    S.OriginalDomainGaugeAdmissionOutput →
    ∀ β : T 1,
    ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (hX : (X : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D m),
    let enc := fun x : X =>
      (⟨x.val, by rw [← show (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ
        A.val.val D 1 m from hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ (incl : X → S.Configuration),
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →

    ∀ incl₀ : X → S.Configuration,
    (∀ (x : X) (v : T 1),
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m φ (enc x) v →
      phys (incl₀ x) (β+v)) →
    let Sol := ASDClosedGraph.IsSolution E J S.atlas g μ A D m (fun _ => 1)
    (∀ x, Sol x → ∀ y, S.Equivalent x y → Sol y) →
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (L : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
      (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y) (Γ : X →L[ℝ] V),
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val, 0)) →
    (∀ x, q (L x) = -Γ x) → (∀ x, q (B x x) = 0) →
    let f := fun x : X => L x + (1/2:ℝ) • B x x
    (∀ x, Sol (incl x) ↔ (WithLp.ofLp (f x).val).2 = 0) →
    ∀ (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
    Function.Injective Aall →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →

    ∀ (j : T 0), (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
    ∀ P₁ : X →L[ℝ] X,
    (∀ (x : X) (U : T 1), PhysOne x U →
      (P₁ x = 0 ↔ ∀ᵐ q ∂μ,
        ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
            (ASDAdjoint.AdjointFiber.toEnd _ (U q ![v]) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (U q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s))) →
    incl₀ = incl ∧ (∀ x, Sol (incl x) ↔ f x = σ (-Γ x)) ∧
      (∀ x y, S.Equivalent (incl x) (incl y) → f x = σ (-Γ x) → f y = σ (-Γ y)) ∧
      (∀ x y, P₁ x = 0 → P₁ y = 0 → B x y = 0) := the_same_two_literal_high_inclusions_supply_the_saturated_solution_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameHighInclusionsSupplyTheSaturatedEquation
