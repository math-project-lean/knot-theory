import Incoming738OrbitCutoff
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001
universe u

theorem incoming738_physical_separator (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)
    (hS : S.GeometryConditions) (hn : 0<n) (a b : incomingCapBall)
    (different : incomingNativeBallMap n a ≠ incomingNativeBallMap n b) :
    ∃ F : incomingCapBall → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ q,F (incomingMetricDeck n 1 q)=F q) ∧ F a=0 ∧ F b=1 ∧
      ∃ C : Set incomingCapBall, IsCompact C ∧ (∀ q∉C,F q=1) ∧
      ∃ K : ℝ,0<K ∧ ∀ q v,
        abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F q v) ≤ K*Real.sqrt (incomingGlobalTensor x d S hn q v v) := by
  classical
  letI : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  obtain ⟨f,sf,fa,fb,C,hC,out⟩ := incoming738_orbit_cutoff n hn a b different
  let F := incoming738Average n f
  have sF : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F := incoming738Average_smooth n f sf
  let Q := ⋃ j : Fin n, (incomingMetricDeck n (j.val:ℤ)) ⁻¹' C
  have hQ : IsCompact Q := isCompact_iUnion (fun j=>
    (incomingMetricDeck n (j.val:ℤ)).toHomeomorph.isCompact_preimage.mpr hC)
  have oF : ∀ q∉Q,F q=1 := by
    intro q hq
    apply incoming738Average_one n hn f q
    intro j hj
    apply out
    intro h
    apply hq
    apply mem_iUnion.mpr
    refine ⟨⟨j,hj⟩,?_⟩
    change incomingMetricDeck n (j:ℤ) q ∈ C
    rwa [← incomingMetricDeck_iterate n j]
  have sF1 : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) 1 F := sF.of_le (by simp)
  have cl : Continuous (fun z : TangentBundle (𝓡 4) incomingCapBall =>
      mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F z.proj z.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous).comp
      (sF1.continuous_tangentMap (by simp))
  have outside : ∀ q∉Q,mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F q=0 := by
    intro q hq
    have eqc : F =ᶠ[𝓝 q] (fun _=>1) := by
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hq] with z hz
      exact oF z hz
    simpa only [mfderiv_const,ContinuousLinearMap.comp_zero] using
      eqc.mfderiv_eq (I:=𝓡 4) (I':=𝓘(ℝ,ℝ))
  obtain ⟨K,hK,bd⟩ := compactSupportedPhysicalDualBound (𝓡 4) (incomingGlobalTensor x d S hn)
    (incomingGlobalTensor_positive x d S hn)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
    (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F) cl Q hQ outside
  exact ⟨F,sF,incoming738Average_invariant n hn f,incoming738Average_zero n f a fa,
    incoming738Average_one n hn f b fb,Q,hQ,oF,K,hK,bd⟩
#print axioms incoming738_physical_separator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
