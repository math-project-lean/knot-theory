import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
import KnotHolonomy.ContractRevision20261020.NativeCovariantVariationBridge

/-! Reference curvature is recovered from an actual original solution.
The closure defining that solution supplies one genuine original core graph
point.  The exact Cartan polynomial then subtracts the derivative and
commutator of that SAME core connection difference from its SAME curvature.
No independent nonemptiness assumption is placed on the original core graph. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureFromSolution
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeWeakCurvatureConstruction NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors

universe u v w

private def bilinearMultilinear {T : Type v} {W : Type w}
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [ContinuousSMul ℝ T] [T2Space T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : T →L[ℝ] T →L[ℝ] W) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W where
  toFun z := B (z 0) (z 1)
  map_update_add' z i x y := by
    fin_cases i <;> simp [map_add]
  map_update_smul' z i r x := by
    fin_cases i <;> simp [map_smul]
  cont := by
    letI : IsModuleTopology ℝ T := isModuleTopologyOfFiniteDimensional
    letI : IsModuleTopology ℝ W := isModuleTopologyOfFiniteDimensional
    have hB : Continuous (fun t : T × T => B t.1 t.2) :=
      IsModuleTopology.continuous_bilinear_of_finite_left
        ((ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap)
    have hc : Continuous (fun z : Fin 2 → T => (z 0, z 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    exact hB.comp hc

private theorem bilinearMultilinear_apply {T : Type v} {W : Type w}
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [ContinuousSMul ℝ T] [T2Space T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : T →L[ℝ] T →L[ℝ] W) (z : Fin 2 → T) :
    bilinearMultilinear B z = B (z 0) (z 1) := rfl

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

private theorem one_smul_tensor (a : ASDAdjoint.CovariantTensor E 1) :
    (fun q => (1 : ℝ) • a q) = a := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  change (1 : ℝ) • a q v = a q v
  exact one_smul ℝ _

/-- The existing actual Cartan adjoint derivative, bundled by its proved
tensoriality in the two original tangent fields. -/
def nativeCartanBilinear (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] Fiber E q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact TensorialAt.mkHom₂
    (fun X Y => cartanDerivativeAction AdjointModel Dref.val a X Y q) q
    (fun Y _ => cartanDerivativeAction_tensorial_left AdjointModel Dref.val a ha Y q)
    (fun X _ => cartanDerivativeAction_tensorial_right AdjointModel Dref.val a ha X q)

def nativeCartanForm (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a) : ASDClosedGraph.TwoForm E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q
  refine {
    toContinuousMultilinearMap := bilinearMultilinear
      (T := TangentSpace (𝓡 4) q) (nativeCartanBilinear E J Aref Dref a ha q)
    map_eq_zero_of_eq' := ?_ }
  intro z i j hij hne
  change bilinearMultilinear (nativeCartanBilinear E J Aref Dref a ha q) z = 0
  rw [bilinearMultilinear_apply, fin_two_equal_coordinates z i j hij hne]
  change cartanDerivativeAction AdjointModel Dref.val a
    (FiberBundle.extend (Model 4) (z 1)) (FiberBundle.extend (Model 4) (z 1)) q = 0
  simp only [cartanDerivativeAction, _root_.VectorField.mlieBracket_self,
    Pi.zero_apply, map_zero, sub_self, sub_zero]

theorem nativeCartanForm_apply (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (X Y : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (q : ASDGeometry.Complement G) :
    nativeCartanForm E J Aref Dref a ha q ![X q, Y q] =
      (letI := G.ambientCharts; letI := G.ambientManifold
        letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
        cartanDerivativeAction AdjointModel Dref.val a X Y q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change nativeCartanBilinear E J Aref Dref a ha q (X q) (Y q) = _
  exact TensorialAt.mkHom₂_apply
    (fun Y _ => cartanDerivativeAction_tensorial_left AdjointModel Dref.val a ha Y q)
    (fun X _ => cartanDerivativeAction_tensorial_right AdjointModel Dref.val a ha X q)
    ((hX q).mdifferentiableAt (by simp)) ((hY q).mdifferentiableAt (by simp))

/-- Exact finite change of the original Cartan curvature, on all original
smooth tests, with its actual derivative tensor and actual commutator. -/
theorem nativeCurvature_add_expansion (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (hs : ASDAdjoint.SmoothOriginalSection E s) (q : ASDGeometry.Complement G) :
    ASDClosedGraph.nativeCurvatureAction E
      (ASDAdjoint.addToConnection E Aref.val.val a) X Y s q =
      ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y s q +
        AdjointFiber.toEnd _ (nativeCartanForm E J Aref Dref a ha q ![X q, Y q]) (s q) +
        AdjointFiber.toEnd _
          (actualCommutator (E.Fiber q) (a q ![X q]) (a q ![Y q])) (s q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hBX := originalCovariantContraction_smooth E Aref.val s hs X hX
  have hBY := originalCovariantContraction_smooth E Aref.val s hs Y hY
  have haX : SmoothOriginalSection E
      (fun p => AdjointFiber.toEnd _ (a p (fun _ => X p)) (s p)) := by
    simpa only [oneFormLinear_apply] using
      originalAdjointEnd_section_smooth E J (fun p => oneFormLinear a p (X p))
        (originalOneForm_contraction_smooth E J a ha X hX) s hs
  have haY : SmoothOriginalSection E
      (fun p => AdjointFiber.toEnd _ (a p (fun _ => Y p)) (s p)) := by
    simpa only [oneFormLinear_apply] using
      originalAdjointEnd_section_smooth E J (fun p => oneFormLinear a p (Y p))
        (originalOneForm_contraction_smooth E J a ha Y hY) s hs
  have hp := nativeCurvature_scaled_polynomial E Aref.val.val a X Y s
    hBX hBY haX haY q 1
  rw [nativeReferenceVariation_eq_cartan E J Aref Dref a ha X Y s hX hY hs q,
    ← nativeCartanForm_apply E J Aref Dref a ha X Y hX hY q] at hp
  rw [one_smul_tensor E a] at hp
  simpa only [one_smul, one_mul, Matrix.cons_fin_one, actualCommutator_apply] using hp

/-- The curvature of Aref recovered from the same core difference and the
same supplied genuine curvature of Aref+a. -/
def subtractCoreCurvature (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (F : ASDClosedGraph.TwoForm E) : ASDClosedGraph.TwoForm E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => F q - nativeCartanForm E J Aref Dref a ha q -
    connectionCommutator (E.Fiber q) (T := TangentSpace (𝓡 4) q) (a q)

theorem subtractCoreCurvature_represents (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.CurvatureRepresents E
      (ASDAdjoint.addToConnection E Aref.val.val a) F) :
    ASDClosedGraph.CurvatureRepresents E Aref.val.val
      (subtractCoreCurvature E J Aref Dref a ha F) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y s hX hY hs q
  have h := hF X Y s hX hY hs q
  rw [nativeCurvature_add_expansion E J Aref Dref a ha X Y s hX hY hs q] at h
  simp only [subtractCoreCurvature, ContinuousAlternatingMap.sub_apply,
    originalAdjointEnd_sub_apply, connectionCommutator_apply]
  rw [← h]
  abel

variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (m : ℕ)

/-- A reference-curvature representation genuinely follows from each
original solution; original core graph nonemptiness is derived from closure. -/
theorem referenceCurvature_from_originalSolution
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ∃ Fref : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  rcases u.property with ⟨b, _hb, hu⟩
  have hc : (closure (ASDClosedGraph.CoreGraph E J atlas g μ Aref Dref m
      (fun _ => 1))).Nonempty := ⟨(u.val, b), hu⟩
  obtain ⟨uv, a₀, b₀, F₀, _ha₀, _hb₀, hF₀, _hEquation⟩ := hc.of_closure
  have ha : CovariantSobolev.SmoothTensor AdjointModel a₀.val.val := a₀.val.property.1
  have hF : ASDClosedGraph.CurvatureRepresents E
      (ASDAdjoint.addToConnection E Aref.val.val a₀.val.val) F₀ := by
    change ASDClosedGraph.CurvatureRepresents E
      (ASDAdjoint.addToConnection E Aref.val.val
        (fun q => (1 : ℝ) • a₀.val.val q)) F₀ at hF₀
    rw [one_smul_tensor E a₀.val.val] at hF₀
    exact hF₀
  exact ⟨subtractCoreCurvature E J Aref Dref a₀.val.val ha F₀,
    subtractCoreCurvature_represents E J Aref Dref a₀.val.val ha F₀ hF⟩

#print axioms nativeCartanForm
#print axioms subtractCoreCurvature_represents
#print axioms referenceCurvature_from_originalSolution

end KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureFromSolution
