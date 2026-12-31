import KnotHolonomy.Unknotting.DiagramEquivalence.FixedChartCrossing
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.CrossingCenterDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.CrossingGapTransversality
import KnotHolonomy.Unknotting.DiagramEquivalence.CircleIntervalMotion

/-!
# An actual geometric crossing is one flip of a constructed diagram

The movie is moved into the fixed sphere chart by a genuine ambient motion.
An explicit identity-connected shear makes the event projection transverse;
relative Sard constructs a regular central projection while preserving both
complete event germs. Actual tracked height signs then classify the two nearby
sides, and genuine interval, shear, and radial ambient motions connect those
sides to the original endpoints. No central diagram, classification, or endpoint
ambient equivalence is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.GeometricCrossingDiagram
open RelativeCrossingDiagram CircleTangentComparison CrossingGapTransversality
open KnotType
abbrev Space := PlanarLift.Space

/-- The actual angular derivative commutes with an actual continuous linear map. -/
theorem angularVelocity_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Space →L[ℝ] E) (f : Circle → Space)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (z : Circle) :
    angularVelocity (fun x => A (f x)) z = A (angularVelocity f z) := by
  have hd : HasDerivAt (fun s : ℝ => f (z * Circle.exp s)) (angularVelocity f z) 0 :=
    ((hf.comp (contMDiff_const.mul contMDiff_circleExp)).contDiff.differentiable (by simp) 0).hasDerivAt
  exact (A.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

/-- Apply the explicit determinant-one shear to the entire actual movie. -/
def shearedFamily (F : ℝ × Circle → Space) (a b : ℝ) (x : ℝ × Circle) : Space :=
  shearCLE a b (F x)

theorem shearedFamily_smooth (F : ℝ × Circle → Space)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) (a b : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (shearedFamily F a b) :=
  (shearCLE a b).toDiffeomorph.contMDiff.comp hF

theorem shearedFamily_angularVelocity (F : ℝ × Circle → Space)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) (a b : ℝ) (z : Circle) :
    angularVelocity (fun x => shearedFamily F a b (0, x)) z =
      shearCLE a b (angularVelocity (fun x => F (0, x)) z) :=
  angularVelocity_comp_clm (shearCLE a b).toContinuousLinearMap (fun x => F (0, x))
    (hF.comp (contMDiff_const.prodMk contMDiff_id)) z

theorem shearedFamily_timeVelocity (F : ℝ × Circle → Space)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) (a b : ℝ) (z : Circle) :
    timeVelocity (shearedFamily F a b) z = shearCLE a b (timeVelocity F z) := by
  have hd : HasDerivAt (fun t : ℝ => F (t, z)) (timeVelocity F z) 0 :=
    ((hF.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) 0).hasDerivAt
  exact ((shearCLE a b).hasFDerivAt.comp_hasDerivAt 0 hd).deriv

theorem movie_angularVelocity_of_germ (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (a : FinitePerturbation.VectorCoeff) {z : Circle} (hz : χ =ᶠ[𝓝 z] (fun _ => 0)) :
    angularVelocity (fun x => movie F χ a (0, x)) z =
      angularVelocity (fun x => F (0, x)) z := by
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s : ℝ => z * Circle.exp s) :=
    contMDiff_const.mul contMDiff_circleExp
  have hc := hcurve.continuous.continuousAt (x := (0 : ℝ))
  have hct : Tendsto (fun s : ℝ => z * Circle.exp s) (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa using hc.tendsto
  have hzero : ∀ᶠ s in 𝓝 (0 : ℝ), χ (z * Circle.exp s) = 0 := hct.eventually hz
  have he : (fun s : ℝ => movie F χ a (0, z * Circle.exp s)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => F (0, z * Circle.exp s)) := by
    filter_upwards [hzero] with s hs
    exact movie_eq_of_cutoff_zero F χ a hs
  exact he.deriv_eq

theorem movie_timeVelocity_of_germ (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (a : FinitePerturbation.VectorCoeff) {z : Circle} (hz : χ =ᶠ[𝓝 z] (fun _ => 0)) :
    timeVelocity (movie F χ a) z = timeVelocity F z := by
  have he : (fun t : ℝ => movie F χ a (t, z)) = fun t => F (t, z) :=
    funext fun _ => movie_eq_of_cutoff_zero F χ a hz.eq_of_nhds
  exact congrArg (fun f : ℝ → Space => deriv f 0) he

/-- Construct the actual transverse shear and relative genericization, preserving
all three actual event vectors needed for the tracked height-gap theorem. -/
theorem exists_genericized_transverse_movie (F : ℝ × Circle → Space)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun x => F (0, x)) z)
    {p q : Circle} (hpq : p ≠ q) (hvalue : F (0, p) = F (0, q))
    (honly : ∀ x y, x ≠ y → F (0, x) = F (0, y) → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hoff : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → Injective (fun x => F (t, x)))
    (hli : LinearIndependent ℝ
      ![angularVelocity (fun x => F (0, x)) p, angularVelocity (fun x => F (0, x)) q,
        timeVelocity F p - timeVelocity F q]) :
    ∃ a b : ℝ, ∃ d : GenericizedMovieData (shearedFamily F a b) p q,
      LinearIndependent ℝ
        ![angularVelocity (fun x => movie (shearedFamily F a b) d.cutoff d.coefficient (0, x)) p,
          angularVelocity (fun x => movie (shearedFamily F a b) d.cutoff d.coefficient (0, x)) q,
          timeVelocity (movie (shearedFamily F a b) d.cutoff d.coefficient) p -
            timeVelocity (movie (shearedFamily F a b) d.cutoff d.coefficient) q] := by
  have hpair : LinearIndependent ℝ
      ![angularVelocity (fun x => F (0, x)) p, angularVelocity (fun x => F (0, x)) q] := by
    convert hli.comp (Fin.castAdd 1 : Fin 2 → Fin 3) (Fin.castAdd_injective 2 1) using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨a, b, hplane⟩ := exists_shear_transverse_projection _ _ hpair
  have hS := shearedFamily_smooth F hF a b
  have hS0 : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => shearedFamily F a b (0, x)) :=
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  have htrans : LinearIndependent ℝ
      ![angularTangent (fun x => PlanarLift.projection (shearedFamily F a b (0, x))) p,
        angularTangent (fun x => PlanarLift.projection (shearedFamily F a b (0, x))) q] := by
    change LinearIndependent ℝ
      ![angularVelocity (fun x => PlanarLift.projection (shearedFamily F a b (0, x))) p,
        angularVelocity (fun x => PlanarLift.projection (shearedFamily F a b (0, x))) q]
    rw [angularVelocity_comp_clm PlanarLift.projection _ hS0,
      angularVelocity_comp_clm PlanarLift.projection _ hS0,
      shearedFamily_angularVelocity F hF, shearedFamily_angularVelocity F hF]
    exact hplane
  have hregS : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space)
      (fun x => shearedFamily F a b (0, x)) z :=
    fun z => (shearCLE a b).isDiffImmersionAt.comp (hreg z)
  have hvalS : shearedFamily F a b (0, p) = shearedFamily F a b (0, q) :=
    congrArg (shearCLE a b) hvalue
  have honlyS : ∀ x y, x ≠ y → shearedFamily F a b (0, x) = shearedFamily F a b (0, y) →
      (x = p ∧ y = q) ∨ (x = q ∧ y = p) :=
    fun x y hxy he => honly x y hxy ((shearCLE a b).injective he)
  have hoffS : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → Injective (fun x => shearedFamily F a b (t, x)) :=
    fun t ht hn => (shearCLE a b).injective.comp (hoff t ht hn)
  obtain ⟨d, -⟩ := exists_movie_genericization (shearedFamily F a b) hS hregS hpq hvalS honlyS hoffS
    htrans (show (0 : ℝ) < 1 by norm_num)
  refine ⟨a, b, d, ?_⟩
  rw [movie_angularVelocity_of_germ _ _ _ d.cutoff_first,
    movie_angularVelocity_of_germ _ _ _ d.cutoff_second,
    movie_timeVelocity_of_germ _ _ _ d.cutoff_first,
    movie_timeVelocity_of_germ _ _ _ d.cutoff_second,
    shearedFamily_angularVelocity F hF, shearedFamily_angularVelocity F hF,
    shearedFamily_timeVelocity F hF, shearedFamily_timeVelocity F hF, ← map_sub]
  convert hli.map' (shearCLE a b).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (shearCLE a b).injective) using 1
  ext i
  fin_cases i <;> rfl

variable {K L : Representative}

theorem fixed_family_embedding (h : CrossingHomotopy K L) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hne : t ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => FixedChartCrossing.family h (t, x)) := by
  have hs := FixedChartCrossing.family_slice_smooth h t
  exact ⟨circle_isImmersion_of_isDiffImmersionAt hs (FixedChartCrossing.family_regular h t ht),
    (hs.continuous.isClosedEmbedding (FixedChartCrossing.family_injective_off_event h t ht hne)).isEmbedding⟩

/-- Interval, shear, and radial motions are actual S3 motions whose endpoint
maps carry the original fixed-chart sample to the genericized literal slice. -/
theorem exists_sample_motion (h : CrossingHomotopy K L) (a b : ℝ)
    (d : GenericizedMovieData (shearedFamily (FixedChartCrossing.family h) a b) h.first h.second)
    (e t : ℝ) (ht : |t| < d.radius) (hne : t ≠ 0)
    (hemb : ∀ s ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
      (fun x => FixedChartCrossing.family h ((1 - s) * e + s * t, x))) :
    ∃ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ S3,
      ∀ x, Ψ.final (SphereChart.embedding (FixedChartCrossing.family h (e, x))) =
        SphereChart.embedding (movie (shearedFamily (FixedChartCrossing.family h) a b)
          d.cutoff d.coefficient (t, x)) := by
  obtain ⟨Φ, hΦ⟩ := CircleIntervalMotion.exists_sphere_interval_motion
    (FixedChartCrossing.family h) (FixedChartCrossing.family_smooth h) e t hemb
  have hcompact : IsCompact (range (fun x => FixedChartCrossing.family h (t, x))) :=
    isCompact_range (FixedChartCrossing.family_slice_smooth h t).continuous
  obtain ⟨Ψ, hΨ⟩ := exists_sphere_shear_motion a b
    (range (fun x => FixedChartCrossing.family h (t, x))) hcompact
  have hΨfinal (x : Circle) : Ψ.final (SphereChart.embedding (FixedChartCrossing.family h (t, x))) =
      SphereChart.embedding (shearedFamily (FixedChartCrossing.family h) a b (t, x)) := by
    simpa [TauCeti.Diffeotopy.final_apply, shearedFamily] using
      hΨ 1 (FixedChartCrossing.family h (t, x)) ⟨x, rfl⟩
  obtain ⟨Ω, hΩ⟩ := d.sphere_radial_motion
    (shearedFamily_smooth (FixedChartCrossing.family h) (FixedChartCrossing.family_smooth h) a b) ht hne
  refine ⟨Φ.trans (Ψ.trans Ω), ?_⟩
  intro x
  rw [TauCeti.Diffeotopy.final_trans, TauCeti.Diffeotopy.final_trans]
  change Ω.final (Ψ.final (Φ.final (SphereChart.embedding (FixedChartCrossing.family h (e, x))))) = _
  rw [hΦ x, hΨfinal x, hΩ x]

/-- The negative sample's actual representative has the original source knot class. -/
theorem negative_sample_class (h : CrossingHomotopy K L) (a b : ℝ)
    (d : GenericizedMovieData (shearedFamily (FixedChartCrossing.family h) a b) h.first h.second)
    {t : ℝ} (ht : |t| < d.radius) (htI : t ∈ Icc (-1 : ℝ) 1) (hneg : t < 0)
    (R : Representative)
    (hR : ∀ x, R x = SphereChart.embedding
      (movie (shearedFamily (FixedChartCrossing.family h) a b) d.cutoff d.coefficient (t, x))) :
    mk K = mk R := by
  have hemb : ∀ s ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
      (fun x => FixedChartCrossing.family h ((1 - s) * (-1) + s * t, x)) := by
    intro s hs
    have hi : (1 - s) * (-1) + s * t ∈ Icc (-1 : ℝ) 1 :=
      (convex_Icc (-1 : ℝ) 1) (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) htI
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hn : (1 - s) * (-1) + s * t ∈ Iio (0 : ℝ) :=
      (convex_Iio (0 : ℝ)) (show (-1 : ℝ) ∈ Iio (0 : ℝ) by norm_num) hneg
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
    exact fixed_family_embedding h hi (ne_of_lt hn)
  obtain ⟨Ψ, hΨ⟩ := exists_sample_motion h a b d (-1) t ht (ne_of_lt hneg) hemb
  have hfixed (x : Circle) : (FixedChartCrossing.motion h).final (K x) =
      SphereChart.embedding (FixedChartCrossing.family h (-1, x)) := by
    simpa only [FixedChartCrossing.sphereFamily, h.source] using
      (FixedChartCrossing.embedding_family h (-1) x).symm
  apply (mk_eq_mk_iff K R).mpr
  apply AmbientEquiv.of_diffeotopy ((FixedChartCrossing.motion h).trans Ψ)
  intro x
  rw [TauCeti.Diffeotopy.final_trans]
  change Ψ.final ((FixedChartCrossing.motion h).final (K x)) = R x
  rw [hfixed x, hΨ x, ← hR x]

/-- The positive sample's actual representative has the original target knot class. -/
theorem positive_sample_class (h : CrossingHomotopy K L) (a b : ℝ)
    (d : GenericizedMovieData (shearedFamily (FixedChartCrossing.family h) a b) h.first h.second)
    {t : ℝ} (ht : |t| < d.radius) (htI : t ∈ Icc (-1 : ℝ) 1) (hpos : 0 < t)
    (R : Representative)
    (hR : ∀ x, R x = SphereChart.embedding
      (movie (shearedFamily (FixedChartCrossing.family h) a b) d.cutoff d.coefficient (t, x))) :
    mk L = mk R := by
  have hemb : ∀ s ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
      (fun x => FixedChartCrossing.family h ((1 - s) * 1 + s * t, x)) := by
    intro s hs
    have hi : (1 - s) * 1 + s * t ∈ Icc (-1 : ℝ) 1 :=
      (convex_Icc (-1 : ℝ) 1) (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) htI
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hn : (1 - s) * 1 + s * t ∈ Ioi (0 : ℝ) :=
      (convex_Ioi (0 : ℝ)) (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num) hpos
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
    exact fixed_family_embedding h hi (ne_of_gt hn)
  obtain ⟨Ψ, hΨ⟩ := exists_sample_motion h a b d 1 t ht (ne_of_gt hpos) hemb
  have hfixed (x : Circle) : (FixedChartCrossing.motion h).final (L x) =
      SphereChart.embedding (FixedChartCrossing.family h (1, x)) := by
    simpa only [FixedChartCrossing.sphereFamily, h.target] using
      (FixedChartCrossing.embedding_family h 1 x).symm
  apply (mk_eq_mk_iff L R).mpr
  apply AmbientEquiv.of_diffeotopy ((FixedChartCrossing.motion h).trans Ψ)
  intro x
  rw [TauCeti.Diffeotopy.final_trans]
  change Ψ.final ((FixedChartCrossing.motion h).final (L x)) = R x
  rw [hfixed x, hΨ x, ← hR x]

/-- Every actual geometric crossing homotopy is the single flip of some
constructed diagram, with either crossing orientation allowed. This does not
assert Reidemeister completeness for arbitrary diagrams or unknotting equality. -/
theorem crossingHomotopy_exists_diagram_flip (h : CrossingHomotopy K L) :
    ∃ D : Diagram, ∃ c : OrderedDouble D.curve,
      (mk K = D.realize ∧ mk L = (D.flip c).realize) ∨
      (mk K = (D.flip c).realize ∧ mk L = D.realize) := by
  let F := FixedChartCrossing.family h
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F := FixedChartCrossing.family_smooth h
  have hli : LinearIndependent ℝ
      ![angularVelocity (fun x => F (0, x)) h.first, angularVelocity (fun x => F (0, x)) h.second,
        timeVelocity F h.first - timeVelocity F h.second] := by
    simpa only [timeVelocity, (FixedChartCrossing.firstVelocity_deriv h).deriv,
      (FixedChartCrossing.secondVelocity_deriv h).deriv, F] using FixedChartCrossing.angular_transverse h
  obtain ⟨a, b, d, hliG⟩ := exists_genericized_transverse_movie F hF
    (FixedChartCrossing.family_regular h 0 (by norm_num)) h.distinct
    (FixedChartCrossing.family_double_point h) (FixedChartCrossing.family_only_double_pair h)
    (FixedChartCrossing.family_injective_off_event h) hli
  let G := movie (shearedFamily F a b) d.cutoff d.coefficient
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ G :=
    (shearedFamily_smooth F hF a b).add
      ((vectorPerturbation_contMDiff d.cutoff d.cutoff_smooth).comp
        (contMDiff_const.prodMk contMDiff_snd))
  have hf0 : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => G (0, x)) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  let D := CrossingCenterDiagram.diagram hf0 h.distinct d.event_equal d.only_double_pair d.projection_regular
  let c := CrossingCenterDiagram.distinguishedPair hf0 h.distinct d.event_equal d.only_double_pair d.projection_regular
  have hc : D.over c = true := CrossingCenterDiagram.distinguishedPair_over
    hf0 h.distinct d.event_equal d.only_double_pair d.projection_regular
  have hbase : ∀ x, SingleCrossingDiagramChambers.planeFamily G (0, x) = D.curve x := fun _ => rfl
  have hcritical : SingleCrossingDiagramChambers.heightFamily G (0, c.val.1) =
      SingleCrossingDiagramChambers.heightFamily G (0, c.val.2) := congrFun d.event_equal 2
  have hother : ∀ e : OrderedDouble D.curve, ¬ D.SameCrossing c e →
      (SingleCrossingDiagramChambers.heightFamily G (0, e.val.1) >
        SingleCrossingDiagramChambers.heightFamily G (0, e.val.2) ↔ D.over e = true) :=
    CrossingCenterDiagram.noncritical_order hf0 h.distinct d.event_equal d.only_double_pair d.projection_regular
  obtain ⟨T, hgap, hchambers⟩ := SingleCrossingDiagramChambers.exists_chambers D hG hbase c hc hcritical hother
  have hcentral : G (0, c.val.1) = G (0, c.val.2) := d.event_equal
  have hsigns := gap_opposite_signs T hG c hcentral hliG
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < d.radius ∧ t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr d.radius_pos) d.radius_pos,
      Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with t ht hr
    exact ⟨abs_lt.mpr ht, ⟨hr.1.le, hr.2.le⟩⟩
  have hnegative : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      (SingleCrossingDiagramChambers.gap T c t < 0 → mk K = (D.flip c).realize) ∧
      (0 < SingleCrossingDiagramChambers.gap T c t → mk K = D.realize) := by
    filter_upwards [hchambers.filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with t ht hs hn
    obtain ⟨ht, hpos, hneg⟩ := ht
    constructor
    · intro hg
      obtain ⟨R, hR, hclass⟩ := (hneg hg).2.2
      exact (negative_sample_class h a b d hs.1 hs.2 hn R hR).trans hclass
    · intro hg
      obtain ⟨R, hR, hclass⟩ := (hpos hg).2.2
      exact (negative_sample_class h a b d hs.1 hs.2 hn R hR).trans hclass
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (SingleCrossingDiagramChambers.gap T c t < 0 → mk L = (D.flip c).realize) ∧
      (0 < SingleCrossingDiagramChambers.gap T c t → mk L = D.realize) := by
    filter_upwards [hchambers.filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with t ht hs hn
    obtain ⟨ht, hpos, hneg⟩ := ht
    constructor
    · intro hg
      obtain ⟨R, hR, hclass⟩ := (hneg hg).2.2
      exact (positive_sample_class h a b d hs.1 hs.2 hn R hR).trans hclass
    · intro hg
      obtain ⟨R, hR, hclass⟩ := (hpos hg).2.2
      exact (positive_sample_class h a b d hs.1 hs.2 hn R hR).trans hclass
  refine ⟨D, c, ?_⟩
  rcases hsigns with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · obtain ⟨t, ht⟩ := (hnegative.and hn).exists
    obtain ⟨u, hu⟩ := (hpositive.and hp).exists
    exact Or.inr ⟨ht.1.1 ht.2, hu.1.2 hu.2⟩
  · obtain ⟨t, ht⟩ := (hnegative.and hn).exists
    obtain ⟨u, hu⟩ := (hpositive.and hp).exists
    exact Or.inl ⟨ht.1.2 ht.2, hu.1.1 hu.2⟩
/-- The saturated quotient-level geometric Crossing relation is represented by
one flip of some actual constructed diagram, in either orientation. -/
theorem crossing_exists_diagram_flip {k l : Knot} (h : Crossing k l) :
    ∃ D : Diagram, ∃ c : OrderedDouble D.curve,
      (k = D.realize ∧ l = (D.flip c).realize) ∨
      (k = (D.flip c).realize ∧ l = D.realize) := by
  obtain ⟨K, L, hK, hL, hcross⟩ := h
  rcases hcross with hforward | hbackward
  · obtain ⟨h⟩ := hforward
    obtain ⟨D, c, hcases⟩ := crossingHomotopy_exists_diagram_flip h
    exact ⟨D, c, by simpa only [hK, hL] using hcases⟩
  · obtain ⟨h⟩ := hbackward
    obtain ⟨D, c, hcases⟩ := crossingHomotopy_exists_diagram_flip h
    refine ⟨D, c, ?_⟩
    rcases hcases with ⟨hLD, hKflip⟩ | ⟨hLflip, hKD⟩
    · exact Or.inr ⟨hK.symm.trans hKflip, hL.symm.trans hLD⟩
    · exact Or.inl ⟨hK.symm.trans hKD, hL.symm.trans hLflip⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.GeometricCrossingDiagram
