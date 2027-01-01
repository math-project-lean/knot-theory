import KnotHolonomy.ContractRevision20261020.NativeAdjointCartanCurvature
import KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound

/-!
The actual induced connection differentiates the actual adjoint commutator
by the Leibniz rule. The bracket section's genuine smoothness is proved using
the original frame conjugation and the fixed model commutator. The derivative
identity then follows from the original induced-action condition on genuine
smooth original sections, not from an assumed bracket-compatible connection.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeUniformCommutatorBound
open NativeAdjointCartanCurvature NativeCurvatureUniqueness
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Smoothness in the original adjoint bundle follows from the actual chart
conjugation law and the continuous bilinear commutator on the fixed model. -/
theorem originalAdjointCommutator_section_smooth
    (T S : Section E) (hT : SmoothSection E J T) (hS : SmoothSection E J S) :
    SmoothSection E J (fun q => actualCommutator (E.Fiber q) (T q) (S q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
    (fun q => (⟨q, actualCommutator (E.Fiber q) (T q) (S q)⟩ :
      TotalSpace AdjointModel (Fiber E)))
  intro q
  let e := trivializationAt AdjointModel (Fiber E) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt AdjointModel (Fiber E) q
  rw [e.contMDiffAt_section_iff hq]
  have hTc := (e.contMDiffAt_section_iff hq).mp (hT q)
  have hSc := (e.contMDiffAt_section_iff hq).mp (hS q)
  have hbilinear : ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞
      (fun x => commutatorContinuous SU2Model (e ⟨x,T x⟩).2 (e ⟨x,S x⟩).2) q :=
    ((commutatorContinuous SU2Model).contMDiffAt.comp q hTc).clm_apply hSc
  apply hbilinear.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  have hc := chart_actualCommutator E J q x hx (T x) (S x)
  change (e ⟨x, actualCommutator (E.Fiber x) (T x) (S x)⟩).2 =
    commutatorContinuous SU2Model (e ⟨x,T x⟩).2 (e ⟨x,S x⟩).2
  exact hc

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The native induced connection is a derivation for the literal original
endomorphism commutator. The tangent direction is arbitrary at the same point. -/
theorem nativeAdjointCommutator_leibniz
    (T S : Section E) (hT : SmoothSection E J T) (hS : SmoothSection E J S)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    Dref.val (fun p => actualCommutator (E.Fiber p) (T p) (S p)) q v =
      actualCommutator (E.Fiber q) (Dref.val T q v) (S q) +
        actualCommutator (E.Fiber q) (T q) (Dref.val S q v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hbr := originalAdjointCommutator_section_smooth E J T S hT hS
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s₀
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_value_exists E q s₀
  have hTs := originalAdjointEnd_section_smooth E J T hT s hs
  have hSs := originalAdjointEnd_section_smooth E J S hS s hs
  have hTSs := originalAdjointEnd_section_smooth E J T hT
    (fun p => AdjointFiber.toEnd _ (S p) (s p)) hSs
  have hSTs := originalAdjointEnd_section_smooth E J S hS
    (fun p => AdjointFiber.toEnd _ (T p) (s p)) hTs
  have haction :
      (fun p => AdjointFiber.toEnd _ (actualCommutator (E.Fiber p) (T p) (S p)) (s p)) =
      (fun p => AdjointFiber.toEnd _ (T p) (AdjointFiber.toEnd _ (S p) (s p)) -
        AdjointFiber.toEnd _ (S p) (AdjointFiber.toEnd _ (T p) (s p))) := by
    funext p
    exact actualCommutator_apply (E.Fiber p) (T p) (S p) (s p)
  have hn : AdjointFiber.toEnd _
      (Dref.val (fun p => actualCommutator (E.Fiber p) (T p) (S p)) q v) (s q) =
      AdjointFiber.toEnd _
        (actualCommutator (E.Fiber q) (Dref.val T q v) (S q) +
          actualCommutator (E.Fiber q) (T q) (Dref.val S q v)) (s q) := by
    rw [Dref.property.2 (fun p => actualCommutator (E.Fiber p) (T p) (S p)) s hbr hs q v]
    unfold derivativeAction
    rw [haction, originalConnection_sub_apply E Aref.val.val _ _ hTSs hSTs q v]
    simp only [originalAdjointEnd_add_apply, actualCommutator_apply]
    rw [Dref.property.2 T (fun p => AdjointFiber.toEnd _ (S p) (s p)) hT hSs q v,
      Dref.property.2 S (fun p => AdjointFiber.toEnd _ (T p) (s p)) hS hTs q v,
      Dref.property.2 T s hT hs q v, Dref.property.2 S s hS hs q v]
    simp only [derivativeAction, map_sub]
    abel
  rw [hsq] at hn
  exact hn

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
