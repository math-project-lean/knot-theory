import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachMeasuredHighPair

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesMeasuredHighRepresentatives

universe u

theorem one_smooth_reference_cut_gives_measured_high_representatives :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let s := S.order
    let W := ASDAdjoint.CovariantTensor E 1
    let φ := S.weight
    0 < ν → S.GeometryConditions → Measured S →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    ∀ (_q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (Y : Submodule ℝ (ASDDomains.JetSpace μ 1 (s-1)))
      (hX : (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s)
      (_hY : (Y : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 (s-1)),
    let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
      ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s φ
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
    ∀ (β : W) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      (incl : X → S.Configuration) (ι : X →L[ℝ] Y),
      Function.Injective incl →
      phys aH β →
      (∀ (x : X) (v : W), phys (enc x) v → read (incl x) (β+v)) →
      (∀ x : X, ∀ᵐ q ∂μ, (ι x).val.ofLp 0 q = φ q • x.val.ofLp 0 q) →
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) →
    ∃ a : X, a.val = aH.val ∧ (incl (-a)).val = 0 ∧
      (∀ x : X, (incl x).val = (ι (a+x)).val) ∧
      (∀ x y, S.Equivalent (incl x) y →
        y ∈ closure {z | ∃ t, S.Equivalent (incl x) (incl t) ∧ incl t = z}) ∧
      ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
        (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
        ∃ t : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (t n))) ∧
          (∀ n, dist (y n) (incl (t n)) < 1 / ((n:ℝ)+1)) ∧
          CauchySeq (incl ∘ t) ∧ CauchySeq (ι ∘ t) := by
  intro K disk ν omega S G P E J g Aref Dref μ s W φ hν hG hM hReg
    q₀ X Y hX hY enc phys read β aH incl ι hinj hβ hi hι H compactDerivative hcut
  obtain ⟨U,_,hstep,_⟩ :=
    OriginalOneFixedGaugeExtendsEachMeasuredHighPair.one_fixed_gauge_extends_each_measured_high_pair
      S hG hM q₀ X hX β incl hinj hi
  exact OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling.one_smooth_reference_cut_gives_actual_cauchy_relabelling
    S hν hG hM hReg X Y hX hY β aH incl ι hβ hi hι U hstep hcut

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let s := S.order
    let W := ASDAdjoint.CovariantTensor E 1
    let φ := S.weight
    0 < ν → S.GeometryConditions → Measured S →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    ∀ (_q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (Y : Submodule ℝ (ASDDomains.JetSpace μ 1 (s-1)))
      (hX : (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s)
      (_hY : (Y : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 (s-1)),
    let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
      ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s φ
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
    ∀ (β : W) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      (incl : X → S.Configuration) (ι : X →L[ℝ] Y),
      Function.Injective incl →
      phys aH β →
      (∀ (x : X) (v : W), phys (enc x) v → read (incl x) (β+v)) →
      (∀ x : X, ∀ᵐ q ∂μ, (ι x).val.ofLp 0 q = φ q • x.val.ofLp 0 q) →
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) →
    ∃ a : X, a.val = aH.val ∧ (incl (-a)).val = 0 ∧
      (∀ x : X, (incl x).val = (ι (a+x)).val) ∧
      (∀ x y, S.Equivalent (incl x) y →
        y ∈ closure {z | ∃ t, S.Equivalent (incl x) (incl t) ∧ incl t = z}) ∧
      ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
        (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
        ∃ t : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (t n))) ∧
          (∀ n, dist (y n) (incl (t n)) < 1 / ((n:ℝ)+1)) ∧
          CauchySeq (incl ∘ t) ∧ CauchySeq (ι ∘ t) := one_smooth_reference_cut_gives_measured_high_representatives.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesMeasuredHighRepresentatives
