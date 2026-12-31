import KnotHolonomy.Unknotting.DiagramEquivalence.GenericIsotopyMovie
import KnotHolonomy.Unknotting.DiagramEquivalence.ActualCuspMove
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalEventAngles
import KnotHolonomy.Unknotting.DiagramEquivalence.ActualTripleMove
import KnotHolonomy.Unknotting.DiagramEquivalence.ActualTangencyMove
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramBridge

/-!
# Actual Reidemeister completeness

A generic embedded spatial movie supplies actual regular-time Diagrams with
the actual third-coordinate height. Critical-time values of the selector
are unused. Local actual moves are assembled over the finite critical set.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterCompleteness
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness

/-- Actual spatial embeddings provide a total choice of diagrams; the
selector is specified only where the actual projection is regular. -/
theorem exists_regular_diagram_family {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t)) (fallback : Diagram) :
    ∃ Q : ℝ → Diagram, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      (∀ z, (Q t).curve z = planeFamily H a t z) ∧
      CompatibleHeight (Q t) (fun z => perturb H a t z 2) := by
  classical
  have hex : ∀ t, t ∈ Icc (0 : ℝ) 1 ∧ t ∉ criticalTimes H a →
      ∃ Q : Diagram, Q.curve = planeFamily H a t ∧
        CompatibleHeight Q (fun z => perturb H a t z 2) ∧
        PlanarLift.lift Q.curve (fun z => perturb H a t z 2) = perturb H a t := by
    intro t ht
    exact exists_diagram_at_noncritical hH ht.1 ht.2 (hemb t ht.1).isEmbedding.injective
  let Q : ℝ → Diagram := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 ∧ t ∉ criticalTimes H a then (hex t ht).choose else fallback
  refine ⟨Q,?_⟩
  intro t ht hn
  have hq := (hex t ⟨ht,hn⟩).choose_spec
  have hsel : Q t = (hex t ⟨ht,hn⟩).choose := dite_eq_left ⟨ht,hn⟩
  rw [hsel]
  exact ⟨fun z => congrFun hq.1 z,hq.2.1⟩

/-- Every critical event in the actual finite generic movie is crossed by a
constructed RI, RII or RIII bridge. Regular spatial intervals supply the gaps. -/
theorem freeEquiv_generic_movie_endpoints {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (Q : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      ∀ z, (Q t).curve z = planeFamily H a t z)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (Q t) (fun z => perturb H a t z 2)) :
    FreeEquiv (Q 0) (Q 1) := by
  apply FiniteMoveAssembly.freeEquiv_endpoints_spatial
    (CuspEndpointGlobalDiagram.actualSpaceMovie H a) Q
    (CuspEndpointGlobalDiagram.actualSpaceMovie_contMDiff hH a)
    (finite_criticalTimes hH hg h0 h1) (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ ht => criticalTimes_mem_Ioo h0 h1 ht) hemb hcurve hheight
  intro t ht
  have hti := criticalTimes_mem_Ioo h0 h1 ht
  rcases CriticalEventAngles.critical_event_angles hH h0 h1 ht with hc | hrii | hriii
  · obtain ⟨p,hp⟩ := hc
    exact ActualCuspMove.exists_punctured_freeEquiv hH hg h0 h1 t hti p hp hemb Q hcurve hheight
  · obtain ⟨x,hxt,hx,hz⟩ := hrii
    subst t
    exact ActualTangencyMove.exists_punctured_freeEquiv hH hg h0 h1 x hx hz hemb Q hcurve hheight
  · obtain ⟨x,hxt,hx,hz⟩ := hriii
    subst t
    exact ActualTripleMove.exists_punctured_freeEquiv hH hg h0 h1 x hx hz hemb Q hcurve hheight

/-- Actual Reidemeister completeness for the independent diagram definition.
The only hypothesis is equality of the actual realized smooth sphere knots.
The generic movie, regular diagrams, local moves, and finite assembly are
constructed by the preceding proved geometric theorems. -/
theorem freeEquiv_of_realize_eq (D E : Diagram) (h : D.realize = E.realize) : FreeEquiv D E := by
  obtain ⟨ρ,H,a,_movie,hH,_ha,hg,_hF,hemb,hzero,hone,h0,h1,hc0,hc1,_hdiagrams⟩ :=
    GenericIsotopyMovie.exists_finite_generic_movie_of_realize_eq D E h
  have hEmb : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t) := hemb
  obtain ⟨Q,hQ⟩ := exists_regular_diagram_family hH hEmb D
  have hcurve := fun t ht hn => (hQ t ht hn).1
  have hheight := fun t ht hn => (hQ t ht hn).2
  have hmove := freeEquiv_generic_movie_endpoints hH hg h0 h1 hEmb Q hcurve hheight
  have h0n : (0 : ℝ) ∉ criticalTimes H a := by
    intro hn
    exact (lt_irrefl (0 : ℝ)) (criticalTimes_mem_Ioo h0 h1 hn).1
  have h1n : (1 : ℝ) ∉ criticalTimes H a := by
    intro hn
    exact (lt_irrefl (1 : ℝ)) (criticalTimes_mem_Ioo h0 h1 hn).2
  have hQ0 := hQ 0 (by norm_num) h0n
  have hQ1 := hQ 1 (by norm_num) h1n
  have hstart : FreeEquiv D (Q 0) := by
    apply RegularDiagramMovie.freeEquiv_of_same_curve_compatible_height D (Q 0) ?_ hc0 hQ0.2
    intro z
    calc
      (Q 0).curve z = planeFamily H a 0 z := hQ0.1 z
      _ = PlanarLift.projection (GenericEmbeddedPlanarMovie.spatialFamily H a (0,z)) := rfl
      _ = PlanarLift.projection (D.spaceCurve z) := congrArg PlanarLift.projection (hzero z)
      _ = D.curve z := D.projection_spaceCurve z
  have hfinish : FreeEquiv (E.reparam ρ) (Q 1) := by
    apply RegularDiagramMovie.freeEquiv_of_same_curve_compatible_height (E.reparam ρ) (Q 1) ?_ hc1 hQ1.2
    intro z
    calc
      (Q 1).curve z = planeFamily H a 1 z := hQ1.1 z
      _ = PlanarLift.projection (GenericEmbeddedPlanarMovie.spatialFamily H a (1,z)) := rfl
      _ = PlanarLift.projection (E.spaceCurve (ρ z)) := congrArg PlanarLift.projection (hone z)
      _ = E.curve (ρ z) := E.projection_spaceCurve (ρ z)
      _ = (E.reparam ρ).curve z := rfl
  exact hstart.trans (hmove.trans (hfinish.symm.trans (E.freeEquiv_reparam ρ).symm))

/-- The independent diagram moves classify exactly the actual realized knots. -/
theorem freeEquiv_iff_realize_eq (D E : Diagram) : FreeEquiv D E ↔ D.realize = E.realize :=
  ⟨FreeEquiv.sound,freeEquiv_of_realize_eq D E⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterCompleteness

