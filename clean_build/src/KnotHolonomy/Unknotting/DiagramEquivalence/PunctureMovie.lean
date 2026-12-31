import KnotHolonomy.Unknotting.DiagramEquivalence.ManifoldSard
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import KnotHolonomy.Unknotting.DiagramEquivalence.SphereMotions
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartRepresentatives

/-!
# Puncturing a smooth sphere movie relative to its endpoints

Sard's theorem selects a moving omitted point that equals the fixed north
pole at both endpoints. A jointly smooth product of actual sphere
reflections moves this point to north. Stationary time reparameterization
then gives a globally smooth movie avoiding north at every real time, with
the original endpoints unchanged.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PunctureMovie

open SphereChart SphereMotions

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The pole opposite to the fixed chart's omitted point. -/
def southPole : S3 := -northPole

/-- Endpoint-vanishing positive interior weight for the moving pole. -/
def beta (t : ℝ) : ℝ := t ^ 2 * (1 - t) ^ 2

@[simp] theorem beta_zero : beta 0 = 0 := by norm_num [beta]
@[simp] theorem beta_one : beta 1 = 0 := by norm_num [beta]

theorem beta_contDiff : ContDiff ℝ ∞ beta := by unfold beta; fun_prop

theorem beta_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < beta t :=
  mul_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos (sub_pos.mpr ht.2))

/-- The zero vector in an inverse stereographic chart maps to the opposite pole. -/
theorem embeddingAt_zero (p : S3) : embeddingAt p 0 = -p := by
  apply Subtype.ext
  change ((stereographic' 3 p).symm (euclideanCoordinates 0) : E4) = -(p : E4)
  rw [map_zero, stereographic'_symm_apply]
  simp

/-- The candidate moving pole; its entire real-time path stays away from south. -/
def polePath (a : R3) (t : ℝ) : S3 := embeddingAt southPole (beta t • a)

@[simp] theorem polePath_zero (a : R3) : polePath a 0 = northPole := by
  simp only [polePath, beta_zero, zero_smul, embeddingAt_zero, southPole, neg_neg]

@[simp] theorem polePath_one (a : R3) : polePath a 1 = northPole := by
  simp only [polePath, beta_one, zero_smul, embeddingAt_zero, southPole, neg_neg]

theorem polePath_contMDiff (a : R3) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (polePath a) :=
  (embeddingAt southPole).contMDiff.comp ((beta_contDiff.smul contDiff_const).contMDiff)

theorem polePath_ne_south (a : R3) (t : ℝ) : polePath a t ≠ southPole := by
  have hm := (stereographic' 3 southPole).map_target
    (show euclideanCoordinates (beta t • a) ∈ (stereographic' 3 southPole).target by simp)
  change (stereographic' 3 southPole).symm (euclideanCoordinates (beta t • a)) ≠ southPole
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hm

/-- Coordinates in the opposite chart. -/
def southCoordinates (x : S3) : R3 :=
  euclideanCoordinates.symm (stereographic' 3 southPole x)

@[simp] theorem southCoordinates_polePath (a : R3) (t : ℝ) :
    southCoordinates (polePath a t) = beta t • a := by
  change euclideanCoordinates.symm
    (stereographic' 3 southPole
      ((stereographic' 3 southPole).symm (euclideanCoordinates (beta t • a)))) = _
  rw [(stereographic' 3 southPole).right_inv (by simp)]
  exact euclideanCoordinates.symm_apply_apply _

/-- Arbitrarily small coefficients produce a moving pole disjoint from the whole movie on I.
Only the original endpoint curves are required to avoid north. -/
theorem exists_small_avoiding_pole (H : ℝ × Circle → S3)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ H)
    (hzero : ∀ z, H (0, z) ≠ northPole) (hone : ∀ z, H (1, z) ≠ northPole)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : R3, ‖a‖ < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : Circle, H (t, z) ≠ polePath a t := by
  let U : TopologicalSpace.Opens (ℝ × Circle) :=
    ⟨{p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ H p ≠ southPole},
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_ne_fun hH.continuous continuous_const)⟩
  let G : U → R3 := fun p => (beta p.val.1)⁻¹ • southCoordinates (H p.val)
  have hchart : stereographic' 3 southPole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
    IsManifold.subset_maximalAtlas ⟨southPole, rfl⟩
  have hcoord : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) ∞
      (fun p : U => southCoordinates (H p.val)) := by
    apply euclideanCoordinates.symm.contDiff.contMDiff.comp
    intro p
    apply (contMDiffAt_of_mem_maximalAtlas hchart (by simpa using p.property.2)).comp p
    exact (hH.comp contMDiff_subtype_val).contMDiffAt
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : U => beta p.val.1) :=
    beta_contDiff.contMDiff.comp (contMDiff_fst.comp contMDiff_subtype_val)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) ∞ G :=
    (hb.inv₀ (fun p => (beta_pos p.property.1).ne')).smul hcoord
  have hcrit : ∀ p : U, ¬ Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) G p) := by
    intro p hs
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) G p).toLinearMap) hs
    change Module.finrank ℝ R3 ≤ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) at hle
    simp [R3, Module.finrank_prod] at hle
  obtain ⟨a, ha, hasmall⟩ := (dense_manifold_regularValues hG).exists_dist_lt (0 : R3) hε
  refine ⟨a, by simpa using hasmall, ?_⟩
  intro t ht z hcollision
  by_cases ht0 : t = 0
  · subst t
    exact hzero z (hcollision.trans (polePath_zero a))
  by_cases ht1 : t = 1
  · subst t
    exact hone z (hcollision.trans (polePath_one a))
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have hsouth : H (t, z) ≠ southPole := by
    rw [hcollision]
    exact polePath_ne_south a t
  let p : U := ⟨(t, z), htI, hsouth⟩
  have hGa : G p = a := by
    change (beta t)⁻¹ • southCoordinates (H (t, z)) = a
    rw [hcollision, southCoordinates_polePath, smul_smul, inv_mul_cancel₀ (beta_pos htI).ne', one_smul]
  exact hcrit p (ha p hGa)


/-- Doubling a nonzero or zero line vector does not change its line reflection. -/
theorem lineReflection_double (u : E4) (x : S3) :
    lineReflection (u + u) x = lineReflection u x := by
  apply Subtype.ext
  change (ℝ ∙ (u + u)).reflection (x : E4) = (ℝ ∙ u).reflection (x : E4)
  have hspan : (ℝ ∙ (u + u)) = ℝ ∙ u := by
    rw [show u + u = (2 : ℝ) • u by module]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) u
  exact congrArg (fun S : Submodule ℝ E4 => S.reflection (x : E4)) hspan

/-- The bisector normal used for one jointly smooth family of sphere motions. -/
def poleNormal (a : R3) (t : ℝ) : E4 := (polePath a t : E4) + (northPole : E4)

theorem poleNormal_ne_zero (a : R3) (t : ℝ) : poleNormal a t ≠ 0 := by
  intro hz
  apply polePath_ne_south a t
  apply Subtype.ext
  exact eq_neg_of_add_eq_zero_left hz

private theorem polePath_interval_contMDiff (a : R3) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : unitInterval × S3 => polePath a (p.1 : ℝ)) :=
  (polePath_contMDiff a).comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)

private theorem polePath_ambient_contMDiff (a : R3) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      (fun p : unitInterval × S3 => (polePath a (p.1 : ℝ) : E4)) :=
  contMDiff_coe_sphere.comp (polePath_interval_contMDiff a)

private theorem poleNormal_contMDiff (a : R3) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      (fun p : unitInterval × S3 => poleNormal a (p.1 : ℝ)) :=
  (polePath_ambient_contMDiff a).add contMDiff_const

/-- One actual jointly smooth sphere diffeotopy carrying the moving pole to north.
The inverse is the reverse product of the same two reflections. -/
def poleDiffeotopy (a : R3) : TauCeti.Diffeotopy (𝓡 3) ∞ S3 where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p => (p.1, lineReflection (poleNormal a (p.1 : ℝ))
            (lineReflection (polePath a (p.1 : ℝ) : E4) p.2))
          invFun := fun p => (p.1, lineReflection (polePath a (p.1 : ℝ) : E4)
            (lineReflection (poleNormal a (p.1 : ℝ)) p.2))
          left_inv := fun p => by
            apply Prod.ext
            · rfl
            · exact (congrArg (lineReflection (polePath a (p.1 : ℝ) : E4))
                (lineReflection_twice (poleNormal a (p.1 : ℝ))
                  (lineReflection (polePath a (p.1 : ℝ) : E4) p.2))).trans
                (lineReflection_twice (polePath a (p.1 : ℝ) : E4) p.2)
          right_inv := fun p => by
            apply Prod.ext
            · rfl
            · exact (congrArg (lineReflection (poleNormal a (p.1 : ℝ)))
                (lineReflection_twice (polePath a (p.1 : ℝ) : E4)
                  (lineReflection (poleNormal a (p.1 : ℝ)) p.2))).trans
                (lineReflection_twice (poleNormal a (p.1 : ℝ)) p.2) }
      contMDiff_toFun := contMDiff_fst.prodMk
        (lineReflection_contMDiff _ _ (poleNormal_contMDiff a)
          (lineReflection_contMDiff _ _ (polePath_ambient_contMDiff a) contMDiff_snd
            (fun p => ne_zero_of_mem_unit_sphere (polePath a (p.1 : ℝ))))
          (fun p => poleNormal_ne_zero a (p.1 : ℝ)))
      contMDiff_invFun := contMDiff_fst.prodMk
        (lineReflection_contMDiff _ _ (polePath_ambient_contMDiff a)
          (lineReflection_contMDiff _ _ (poleNormal_contMDiff a) contMDiff_snd
            (fun p => poleNormal_ne_zero a (p.1 : ℝ)))
          (fun p => ne_zero_of_mem_unit_sphere (polePath a (p.1 : ℝ)))) }
  fst_apply _ := rfl
  snd_apply_zero' x := by
    change lineReflection (poleNormal a 0) (lineReflection (polePath a 0 : E4) x) = x
    simp only [poleNormal, polePath_zero, lineReflection_double, lineReflection_twice]

/-- The moving omitted point is sent to the fixed north pole at each time. -/
theorem poleDiffeotopy_polePath (a : R3) (t : unitInterval) :
    poleDiffeotopy a (t, polePath a (t : ℝ)) = northPole := by
  apply Subtype.ext
  change reflectionEndpoint (polePath a (t : ℝ)) northPole (polePath a (t : ℝ) : E4) = (northPole : E4)
  exact reflectionEndpoint_apply _ _

/-- The sphere motion also ends at the identity, preserving the original final curve pointwise. -/
@[simp] theorem poleDiffeotopy_final_apply (a : R3) (x : S3) :
    (poleDiffeotopy a).final x = x := by
  change lineReflection (poleNormal a 1) (lineReflection (polePath a 1 : E4) x) = x
  simp only [poleNormal, polePath_one, lineReflection_double, lineReflection_twice]

@[simp] theorem poleDiffeotopy_final (a : R3) :
    (poleDiffeotopy a).final = Diffeomorph.refl (𝓡 3) S3 ∞ := by
  apply Diffeomorph.ext
  exact poleDiffeotopy_final_apply a

/-- The smooth stationary real-time map into the unit interval. -/
def stationaryTime (t : ℝ) : unitInterval :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

@[simp] theorem stationaryTime_zero : stationaryTime 0 = 0 := by
  apply Subtype.ext
  exact Real.smoothTransition.zero

@[simp] theorem stationaryTime_one : stationaryTime 1 = 1 := by
  apply Subtype.ext
  exact Real.smoothTransition.one

theorem stationaryTime_contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ stationaryTime := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  exact ⟨Real.smoothTransition.continuous.subtype_mk _, Real.smoothTransition.contDiff.contMDiff⟩

/-- The globally smooth movie obtained from the actual moving sphere frame and stationary time. -/
def puncturedMovie (H : ℝ × Circle → S3) (a : R3) (p : ℝ × Circle) : S3 :=
  poleDiffeotopy a (stationaryTime p.1, H (Real.smoothTransition p.1, p.2))

theorem puncturedMovie_contMDiff (H : ℝ × Circle → S3) (a : R3)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ H) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ (puncturedMovie H a) :=
  (poleDiffeotopy a).contMDiff.comp
    ((stationaryTime_contMDiff.comp contMDiff_fst).prodMk
      (hH.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))

@[simp] theorem puncturedMovie_zero (H : ℝ × Circle → S3) (a : R3) (z : Circle) :
    puncturedMovie H a (0, z) = H (0, z) := by
  simp [puncturedMovie, Real.smoothTransition.zero]

@[simp] theorem puncturedMovie_one (H : ℝ × Circle → S3) (a : R3) (z : Circle) :
    puncturedMovie H a (1, z) = H (1, z) := by
  change poleDiffeotopy a (stationaryTime 1, H (Real.smoothTransition 1, z)) = _
  rw [stationaryTime_one, Real.smoothTransition.one]
  exact poleDiffeotopy_final_apply a _

/-- Avoidance holds at every real time after the explicit stationary reparameterization. -/
theorem puncturedMovie_avoids_north (H : ℝ × Circle → S3) (a : R3)
    (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, H (t, z) ≠ polePath a t)
    (t : ℝ) (z : Circle) : puncturedMovie H a (t, z) ≠ northPole := by
  intro hc
  apply hAvoid (Real.smoothTransition t) (stationaryTime t).property z
  apply ((poleDiffeotopy a).timeSlice (stationaryTime t)).injective
  exact hc.trans (poleDiffeotopy_polePath a (stationaryTime t)).symm

/-- The actual time-slice diffeomorphisms preserve embedding slices. -/
theorem puncturedMovie_isSmoothEmbedding (H : ℝ × Circle → S3) (a : R3)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z => H (t, z))) (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z => puncturedMovie H a (t, z)) := by
  have ht := hemb (Real.smoothTransition t) (stationaryTime t).property
  exact ⟨ht.isImmersion.comp_diffeomorph ((poleDiffeotopy a).timeSlice (stationaryTime t)),
    ((poleDiffeotopy a).timeSlice (stationaryTime t)).toHomeomorph.isEmbedding.comp ht.isEmbedding⟩


/-- The actual fixed-chart coordinate movie. -/
def coordinateMovie (H : ℝ × Circle → S3) (a : R3) (p : ℝ × Circle) : R3 :=
  ChartRepresentatives.chartProjection (puncturedMovie H a p)

theorem coordinateMovie_contMDiff (H : ℝ × Circle → S3) (a : R3)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ H)
    (hAvoid : ∀ t z, puncturedMovie H a (t, z) ≠ northPole) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) ∞ (coordinateMovie H a) := by
  intro p
  have hp : puncturedMovie H a p ∈ ChartRepresentatives.chartProjection.source := by
    simpa using hAvoid p.1 p.2
  exact ((ChartRepresentatives.chartProjection_contMDiffOn _ hp).contMDiffAt
    (ChartRepresentatives.chartProjection.open_source.mem_nhds hp)).comp p
    (puncturedMovie_contMDiff H a hH).contMDiffAt

/-- Re-embedding the coordinate movie exactly recovers the constructed sphere movie. -/
theorem embedding_coordinateMovie (H : ℝ × Circle → S3) (a : R3)
    (hAvoid : ∀ t z, puncturedMovie H a (t, z) ≠ northPole) (t : ℝ) (z : Circle) :
    embedding (coordinateMovie H a (t, z)) = puncturedMovie H a (t, z) := by
  change (stereographic' 3 northPole).symm
    (euclideanCoordinates (euclideanCoordinates.symm
      (stereographic' 3 northPole (puncturedMovie H a (t, z))))) = _
  rw [euclideanCoordinates.apply_symm_apply]
  exact (stereographic' 3 northPole).left_inv (by simpa using hAvoid t z)

@[simp] theorem coordinateMovie_zero (H : ℝ × Circle → S3) (a : R3) (z : Circle) :
    coordinateMovie H a (0, z) =
      euclideanCoordinates.symm (stereographic' 3 northPole (H (0, z))) := by
  rw [coordinateMovie, puncturedMovie_zero]
  rfl

@[simp] theorem coordinateMovie_one (H : ℝ × Circle → S3) (a : R3) (z : Circle) :
    coordinateMovie H a (1, z) =
      euclideanCoordinates.symm (stereographic' 3 northPole (H (1, z))) := by
  rw [coordinateMovie, puncturedMovie_one]
  rfl

/-- Embedding slices remain genuine smooth embeddings in the fixed Euclidean chart. -/
theorem coordinateMovie_isSmoothEmbedding (H : ℝ × Circle → S3) (a : R3)
    (hAvoid : ∀ t z, puncturedMovie H a (t, z) ≠ northPole)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z => H (t, z))) (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, R3) ∞ (fun z => coordinateMovie H a (t, z)) := by
  let K : KnotType.Representative := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (fun z => puncturedMovie H a (t, z)) (puncturedMovie_isSmoothEmbedding H a hemb t)
  exact (ChartRepresentatives.chartRepresentative K (hAvoid t)).isSmoothEmbedding

/-- Relative puncturing exists for every smooth sphere movie whose two original endpoints avoid north. -/
theorem exists_relative_puncturedMovie (H : ℝ × Circle → S3)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ H)
    (hzero : ∀ z, H (0, z) ≠ northPole) (hone : ∀ z, H (1, z) ≠ northPole)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : R3, ‖a‖ < ε ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ (puncturedMovie H a) ∧
      (∀ z, puncturedMovie H a (0, z) = H (0, z)) ∧
      (∀ z, puncturedMovie H a (1, z) = H (1, z)) ∧
      (∀ t z, puncturedMovie H a (t, z) ≠ northPole) := by
  obtain ⟨a, hasmall, ha⟩ := exists_small_avoiding_pole H hH hzero hone hε
  exact ⟨a, hasmall, puncturedMovie_contMDiff H a hH, puncturedMovie_zero H a,
    puncturedMovie_one H a, puncturedMovie_avoids_north H a ha⟩

/-- Every relative sphere movie admits an actual global fixed-chart coordinate movie, with the
original endpoints recovered exactly and embedding slices preserved. Time is explicitly stationary. -/
theorem exists_relative_coordinateMovie (H : ℝ × Circle → S3)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞ H)
    (hzero : ∀ z, H (0, z) ≠ northPole) (hone : ∀ z, H (1, z) ≠ northPole) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (F : ℝ × Circle → R3),
      Φ.final = Diffeomorph.refl (𝓡 3) S3 ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) ∞ F ∧
      (∀ t z, embedding (F (t, z)) =
        Φ (stationaryTime t, H (Real.smoothTransition t, z))) ∧
      (∀ z, embedding (F (0, z)) = H (0, z)) ∧
      (∀ z, embedding (F (1, z)) = H (1, z)) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z => H (t, z))) →
        ∀ t : ℝ, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, R3) ∞ (fun z => F (t, z))) := by
  obtain ⟨a, -, ha⟩ := exists_small_avoiding_pole H hH hzero hone (show (0 : ℝ) < 1 by norm_num)
  have hAvoid := puncturedMovie_avoids_north H a ha
  refine ⟨poleDiffeotopy a, coordinateMovie H a, poleDiffeotopy_final a,
    coordinateMovie_contMDiff H a hH hAvoid, embedding_coordinateMovie H a hAvoid,
    ?_, ?_, coordinateMovie_isSmoothEmbedding H a hAvoid⟩
  · intro z
    rw [embedding_coordinateMovie H a hAvoid, puncturedMovie_zero]
  · intro z
    rw [embedding_coordinateMovie H a hAvoid, puncturedMovie_one]

end KnotHolonomy.Unknotting.DiagramEquivalence.PunctureMovie




