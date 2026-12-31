import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Topology.Homotopy.Contractible
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasPositiveStereographicVolume

noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology DifferentialGeometry.Topology
open scoped _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereIntegralHomologyAtActualPoint


open scoped unitInterval

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B811:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b66c1e33cba1_B811_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin (3 + 1))
private abbrev S3 := ↥(Metric.sphere (0 : E4) 1)

private def original_stereographic_homeomorph (p : S3) : ↥(({p} : Set S3)ᶜ) ≃ₜ E3 := by
  let _ : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
  let chart := stereographic' 3 p
  exact ((Homeomorph.setCongr (stereographic'_source p).symm).trans chart.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ E3))

private theorem euclidean_contraction : ContractibleSpace E3 := by
  apply (contractible_iff_id_nullhomotopic E3).2
  refine ⟨0, ⟨{ toFun := fun tx : I × E3 => (1 - (tx.1 : ℝ)) • tx.2
                continuous_toFun := by fun_prop
                map_zero_left := ?_
                map_one_left := ?_ }⟩⟩
  · intro x
    simp
  · intro x
    simp

run_cmd recordBoundary "ORIGINAL_PUNCTURED_CHART_AND_CONTRACTION"

private theorem positive_integral_homology_zero
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero (integralSingularHomology n X) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj integralSingularCoefficients.{0}
  have hPoint : IsZero (H.obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) n
      integralSingularCoefficients.{0} (TopCat.of Unit) hn
  obtain ⟨p, ⟨h⟩⟩ := id_nullhomotopic X
  let toPoint : TopCat.of X ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const X ())
  let fromPoint : TopCat.of Unit ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const Unit p)
  have h' : TopCat.Homotopy (𝟙 (TopCat.of X)) (toPoint ≫ fromPoint) := h
  have hMap : H.map (𝟙 (TopCat.of X)) = H.map (toPoint ≫ fromPoint) :=
    h'.congr_homologyMap_singularChainComplexFunctor integralSingularCoefficients.{0} n
  apply (IsZero.iff_id_eq_zero _).2
  change 𝟙 (H.obj (TopCat.of X)) = 0
  rw [← H.map_id, hMap, H.map_comp, hPoint.eq_of_src (H.map fromPoint) 0, comp_zero]

run_cmd recordBoundary "POSITIVE_DEGREE_ACTUAL_INTEGRAL_VANISHING"

theorem the_original_quaternion_sphere_integral_h3_is_its_actual_point_relative_h3 :
let E3 := EuclideanSpace ℝ (Fin 3);
let E4 := EuclideanSpace ℝ (Fin (3 + 1));
let S := ↥(Metric.sphere (0 : E4) 1);
let R := integralSingularCoefficients.{0};
∀ p : S,
  let U := ({p} : Set S)ᶜ;
  let incl : TopCat.of ↥U ⟶ TopCat.of S := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩;
  letI : Mono incl := (TopCat.mono_iff_injective incl).2 Subtype.val_injective;
  let Q := SSetPair.of (TopCat.toSSet.map incl);
  Nonempty (↥U ≃ₜ E3) ∧
  IsZero (integralSingularHomology 2 ↥U) ∧ IsZero (integralSingularHomology 3 ↥U) ∧
  IsIso (Q.homologyπ R 3)
:= by
  intro E3 E4 S R p U incl Q
  let e : ↥U ≃ₜ E3 := original_stereographic_homeomorph p
  let _ : ContractibleSpace E3 := euclidean_contraction
  let _ : ContractibleSpace ↥U := e.contractibleSpace
  have h₂ : IsZero (integralSingularHomology 2 ↥U) :=
    positive_integral_homology_zero ↥U 2 (by decide)
  have h₃ : IsZero (integralSingularHomology 3 ↥U) :=
    positive_integral_homology_zero ↥U 3 (by decide)
  refine ⟨⟨e⟩, h₂, h₃, ?_⟩
  have hLeft₂ : IsZero (Q.left.homology R 2) := h₂
  have hLeft₃ : IsZero (Q.left.homology R 3) := h₃
  have hFirst : SSet.homologyMap Q.hom R 3 = 0 := hLeft₃.eq_of_src _ _
  have hLast : Q.homologyδ R 3 2 = 0 := hLeft₂.eq_of_tgt _ _
  let _ : Mono (Q.homologyπ R 3) :=
    (ShortComplex.exact_iff_mono _ hFirst).1 (Q.homology_exact₂ R 3)
  let _ : Epi (Q.homologyπ R 3) :=
    (ShortComplex.exact_iff_epi _ hLast).1 (Q.homology_exact₃ R 3 2)
  exact isIso_of_mono_of_epi (Q.homologyπ R 3)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereIntegralHomologyAtActualPoint

-- The independent fixture retains its registered scoped open in the nested namespace.
set_option linter.ambiguousOpen false
