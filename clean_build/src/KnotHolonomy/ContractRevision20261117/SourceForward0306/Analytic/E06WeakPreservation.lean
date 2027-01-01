import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06AverageTests
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

def shiftTest (d r : ℕ) (y : NativeE d) (φ : compactTests d r) : compactTests d r := by
  refine ⟨fun x => φ.val (x+y), φ.property.1.comp (contDiff_id.add contDiff_const), ?_⟩
  obtain ⟨K,hK,hφ⟩ := φ.property.2
  refine ⟨(fun z : NativeE d => z-y) '' K,hK.image (continuous_id.sub continuous_const),?_⟩
  intro x hx
  apply hφ
  intro hxy
  exact hx ⟨x+y,hxy,by simp⟩

theorem shiftTest_toL2 (d r : ℕ) (y : NativeE d) (φ : compactTests d r) :
    testToL2 d r (shiftTest d r y φ) = translate d r y (testToL2 d r φ) := by
  change (test_memLp d r (shiftTest d r y φ)).toLp (fun x => φ.val (x+y)) =
    translate d r y ((test_memLp d r φ).toLp φ.val)
  rw [translate_toLp]

theorem shiftTest_directional (d r : ℕ) (y v : NativeE d) (φ : compactTests d r) :
    directionalCompactTest d r v (shiftTest d r y φ) =
      shiftTest d r y (directionalCompactTest d r v φ) := by
  apply Subtype.ext
  funext x
  change (fderiv ℝ (fun z => φ.val (z+y)) x) v = (fderiv ℝ φ.val (x+y)) v
  rw [fderiv_comp_add_right]

theorem weakTestPair_translate (d r : ℕ) (y : NativeE d) (u : ChartL2 d r)
    (φ : compactTests d r) :
    weakTestPair d r (translate d r (-y) u) φ = weakTestPair d r u (shiftTest d r y φ) := by
  simp only [weakTestPair_eq_inner,shiftTest_toL2]
  have hh := (translate d r y).inner_map_map (translate d r (-y) u) (testToL2 d r φ)
  rw [translate_add,neg_add_cancel,translate_zero] at hh
  exact hh.symm

theorem weakDerivative_mollify (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u w : ChartL2 d r) (v : NativeE d)
    (hw : ∀ φ : compactTests d r, weakTestPair d r w φ =
      -weakTestPair d r u (directionalCompactTest d r v φ)) (φ : compactTests d r) :
    weakTestPair d r (l2Mollify d r ε hε w) φ =
      -weakTestPair d r (l2Mollify d r ε hε u) (directionalCompactTest d r v φ) := by
  rw [weakTestPair_l2Mollify,weakTestPair_l2Mollify,← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [weakTestPair_translate,hw,shiftTest_directional,weakTestPair_translate,mul_neg]

def mollifiedWeakJets (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) : WeakJetData d r m where
  slot a := l2Mollify d r ε hε (J.slot a)
  weak_step n a j φ := weakDerivative_mollify d r ε hε _ _
    (EuclideanSpace.basisFun (Fin d) ℝ j) (J.weak_step n a j) φ

#print axioms shiftTest_directional
#print axioms weakDerivative_mollify
#print axioms mollifiedWeakJets
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
