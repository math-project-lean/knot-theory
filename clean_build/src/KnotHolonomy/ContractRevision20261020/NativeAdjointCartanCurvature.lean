import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.NativeOriginalSectionCalculus

/-! The native adjoint connection's actual Cartan operator is the
commutator with the SAME original rank-two curvature. This uses the given
induced-connection law on genuine smooth original sections and proves all
regularity needed for its iterated application. No adjoint curvature is
assigned independently. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeAdjointCartanCurvature
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeWeakCurvatureConstruction NativeCurvatureUniqueness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

theorem originalConnection_sub_apply (A : E.NativeConnection)
    (s t : OriginalSection E) (hs : SmoothOriginalSection E s)
    (ht : SmoothOriginalSection E t)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    A (fun p => s p-t p) q v = A s q v-A t q v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hneg : SmoothOriginalSection E (fun p => -t p) := ht.neg_section
  have hadd := originalConnection_add_apply E A s (fun p => -t p) hs hneg q v
  have hsmul := originalConnection_smul_apply E A (-1) t ht q v
  simpa only [neg_one_smul, sub_eq_add_neg] using hadd.trans
    (congrArg (fun x => A s q v+x) (by simpa only [neg_one_smul] using hsmul))

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The literal induced derivative contracted against a genuine smooth
field is a smooth section in the original adjoint bundle. -/
theorem originalAdjointCovariantContraction_smooth
    (T : Section E) (hT : SmoothSection E J T)
    (X : ASDConfiguration.VectorField (G := G)) (hX : ASDConfiguration.SmoothVectorField X) :
    SmoothSection E J (fun q => Dref.val T q (X q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hT' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun q => (⟨q,T q⟩ : TotalSpace AdjointModel (Fiber E))) := hT
  have hD := Dref.property.1.contMDiff.contMDiff (σ := T)
    (by simpa using hT'.contMDiffOn)
  have hD' := contMDiffOn_univ.mp hD
  exact hD'.clm_bundle_apply hX

/-- Expanding the actual twice-induced derivative uses the same Aref,
same original section, and the same two genuine smooth vector fields. -/
theorem nativeAdjoint_second_action
    (T : Section E) (hT : SmoothSection E J T)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (s : OriginalSection E) (hs : SmoothOriginalSection E s) (q : ASDGeometry.Complement G) :
    AdjointFiber.toEnd _ (Dref.val (fun p => Dref.val T p (Y p)) q (X q)) (s q) =
      Aref.val.val (fun p => Aref.val.val
        (fun z => AdjointFiber.toEnd _ (T z) (s z)) p (Y p)) q (X q) -
      Aref.val.val (fun p => AdjointFiber.toEnd _ (T p) (Aref.val.val s p (Y p))) q (X q) -
      Aref.val.val (fun p => AdjointFiber.toEnd _ (T p) (Aref.val.val s p (X p))) q (Y q) +
      AdjointFiber.toEnd _ (T q)
        (Aref.val.val (fun p => Aref.val.val s p (X p)) q (Y q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hsX := originalCovariantContraction_smooth E Aref.val s hs X hX
  have hsY := originalCovariantContraction_smooth E Aref.val s hs Y hY
  have hTs := originalAdjointEnd_section_smooth E J T hT s hs
  have hYTs := originalCovariantContraction_smooth E Aref.val _ hTs Y hY
  have hTsY := originalAdjointEnd_section_smooth E J T hT _ hsY
  have hDTY := originalAdjointCovariantContraction_smooth E J Aref Dref T hT Y hY
  have hDYs :
      (fun p => AdjointFiber.toEnd _ (Dref.val T p (Y p)) (s p)) =
      (fun p => Aref.val.val (fun z => AdjointFiber.toEnd _ (T z) (s z)) p (Y p) -
        AdjointFiber.toEnd _ (T p) (Aref.val.val s p (Y p))) := by
    funext p
    exact Dref.property.2 T s hT hs p (Y p)
  rw [Dref.property.2 (fun p => Dref.val T p (Y p)) s hDTY hs q (X q)]
  unfold derivativeAction
  rw [hDYs, originalConnection_sub_apply E Aref.val.val _ _ hYTs hTsY q (X q)]
  rw [Dref.property.2 T (fun p => Aref.val.val s p (X p)) hT hsX q (Y q)]
  unfold derivativeAction
  abel

/-- Literal Cartan curvature operator of the original induced adjoint
connection, with the actual manifold Lie bracket. -/
def nativeAdjointCartan
    (X Y : ASDConfiguration.VectorField (G := G)) (T : Section E)
    (q : ASDGeometry.Complement G) : Fiber E q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact Dref.val (fun p => Dref.val T p (Y p)) q (X q) -
    Dref.val (fun p => Dref.val T p (X p)) q (Y q) -
    Dref.val T q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)

/-- The SAME Fref represents the original rank-two Cartan operator and
therefore the literal induced adjoint Cartan operator. This is the native
identity needed before pulling that curvature through the actual cover. -/
theorem nativeAdjointCartan_eq_actual_commutator
    (Fref : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (T : Section E) (hT : SmoothSection E J T)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (q : ASDGeometry.Complement G) :
    nativeAdjointCartan E J Aref Dref X Y T q =
      actualCommutator (E.Fiber q) (Fref q ![X q,Y q]) (T q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s₀
  obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_value_exists E q s₀
  have hTs := originalAdjointEnd_section_smooth E J T hT s hs
  have hnative : AdjointFiber.toEnd _ (nativeAdjointCartan E J Aref Dref X Y T q) (s q) =
      ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y
        (fun p => AdjointFiber.toEnd _ (T p) (s p)) q -
      AdjointFiber.toEnd _ (T q)
        (ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y s q) := by
    simp only [nativeAdjointCartan, originalAdjointEnd_sub_apply]
    rw [nativeAdjoint_second_action E J Aref Dref T hT X Y hX hY s hs q,
      nativeAdjoint_second_action E J Aref Dref T hT Y X hY hX s hs q,
      Dref.property.2 T s hT hs q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)]
    simp only [derivativeAction, ASDClosedGraph.nativeCurvatureAction, map_sub]
    abel
  rw [hFref X Y _ hX hY hTs q, hFref X Y s hX hY hs q] at hnative
  rw [hsq] at hnative
  exact hnative

#print axioms originalAdjointCovariantContraction_smooth
#print axioms nativeAdjointCartan_eq_actual_commutator

end KnotHolonomy.ContractRevision20261020.NativeAdjointCartanCurvature
