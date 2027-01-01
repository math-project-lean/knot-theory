import KnotHolonomy.ContractRevision20261020.NativeGlobalBundleConstants
import KnotHolonomy.ContractRevision20261020.NativeSmoothBianchiOperators
import KnotHolonomy.ContractRevision20261020.NativeAdjointCurvatureRecovery
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeAdjointProductRule

/-! Smoothness on the original ordinary complement of the SAME reference
curvature already specified by the native Cartan representation. Genuine
global smooth tests with constant local coordinates recover its value by
the exact su(2) Casimir identity. No regularity of Fref is assumed, and no
second curvature is selected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeWeakCurvatureConstruction
open NativeAdjointCartanCurvature NativeAdjointCurvatureRecovery
open NativeUniformCommutatorBound

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Each literal adjoint Cartan contraction is smooth because the native
induced connection preserves smooth sections and the actual Lie bracket
of the two genuine smooth fields is smooth. -/
theorem originalAdjointCartan_section_smooth
    (T : Section E) (hT : SmoothSection E J T)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X)
    (hY : ASDConfiguration.SmoothVectorField Y) :
    SmoothSection E J (fun q => nativeAdjointCartan E J Aref Dref X Y T q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hXY : ASDConfiguration.SmoothVectorField
      (_root_.VectorField.mlieBracket (𝓡 4) X Y) :=
    (NativeSmoothBianchi.smoothLieBracket
      (⟨X,hX⟩ : NativeSmoothBianchi.SmoothField (G := G))
      (⟨Y,hY⟩ : NativeSmoothBianchi.SmoothField (G := G))).contMDiff
  have hTY := originalAdjointCovariantContraction_smooth E J Aref Dref T hT Y hY
  have hTX := originalAdjointCovariantContraction_smooth E J Aref Dref T hT X hX
  have h1 := originalAdjointCovariantContraction_smooth E J Aref Dref
    (fun q => Dref.val T q (Y q)) hTY X hX
  have h2 := originalAdjointCovariantContraction_smooth E J Aref Dref
    (fun q => Dref.val T q (X q)) hTX Y hY
  have h3 := originalAdjointCovariantContraction_smooth E J Aref Dref T hT
    (_root_.VectorField.mlieBracket (𝓡 4) X Y) hXY
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
    (fun q => (⟨q, nativeAdjointCartan E J Aref Dref X Y T q⟩ :
      TotalSpace AdjointModel (Fiber E)))
  exact (h1.sub_section h2).sub_section h3

include Dref in
/-- The SAME Fref has smooth contractions against every two genuine
smooth original fields. Its smoothness follows from its specified native
curvature action, without a new curvature or a regularity premise. -/
theorem originalReferenceCurvature_contraction_smooth
    (Fref : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X)
    (hY : ASDConfiguration.SmoothVectorField Y) :
    SmoothSection E J (fun q => Fref q ![X q,Y q]) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
    (fun q => (⟨q,Fref q ![X q,Y q]⟩ : TotalSpace AdjointModel (Fiber E)))
  intro q
  let e := trivializationAt AdjointModel (Fiber E) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt AdjointModel (Fiber E) q
  rw [e.contMDiffAt_section_iff hq]
  obtain ⟨S,hS,hSloc⟩ := exists_globalBundleConstants (n := 4) AdjointModel (V := Fiber E)
    q nativeGenerator
  let R : Fin 3 → Section E := fun i x => nativeAdjointCartan E J Aref Dref X Y (S i) x
  have hR (i : Fin 3) : SmoothSection E J (R i) :=
    originalAdjointCartan_section_smooth E J Aref Dref (S i) (hS i) X Y hX hY
  have hRc (i : Fin 3) : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞
      (fun x => (e ⟨x,R i x⟩).2) q :=
    (e.contMDiffAt_section_iff hq).mp (hR i q)
  have hsum : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞
      (fun x => ∑ i : Fin 3, commutatorContinuous SU2Model (nativeGenerator i)
        (e ⟨x,R i x⟩).2) q := by
    simpa only [Function.comp_apply] using
      (ContMDiffAt.sum (t := Finset.univ) (fun i _ =>
        (commutatorContinuous SU2Model (nativeGenerator i)).contMDiffAt.comp q (hRc i)))
  have hrecover :=
    (((1/8 : ℝ) • ContinuousLinearMap.id ℝ AdjointModel).contMDiffAt.comp q hsum)
  apply hrecover.congr_of_eventuallyEq
  filter_upwards [hSloc] with x hx
  have hRi (i : Fin 3) :
      (e ⟨x,R i x⟩).2 = actualCommutator SU2Model
        (e ⟨x,Fref x ![X x,Y x]⟩).2 (nativeGenerator i) := by
    have haction := nativeAdjointCartan_eq_actual_commutator E J Aref Dref
      Fref hFref (S i) (hS i) X Y hX hY x
    have hc := chart_actualCommutator E J q x hx.1 (Fref x ![X x,Y x]) (S i x)
    change (e ⟨x,actualCommutator (E.Fiber x) (Fref x ![X x,Y x]) (S i x)⟩).2 =
      actualCommutator SU2Model (e ⟨x,Fref x ![X x,Y x]⟩).2 (e ⟨x,S i x⟩).2 at hc
    rw [hx.2 i] at hc
    exact (congrArg (fun T : Fiber E x => (e ⟨x,T⟩).2) haction).trans hc
  change (e ⟨x,Fref x ![X x,Y x]⟩).2 =
    (1/8 : ℝ) • ∑ i : Fin 3,
      actualCommutator SU2Model (nativeGenerator i) (e ⟨x,R i x⟩).2
  simp_rw [hRi]
  rw [nativeCasimir, smul_smul]
  norm_num

end KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
