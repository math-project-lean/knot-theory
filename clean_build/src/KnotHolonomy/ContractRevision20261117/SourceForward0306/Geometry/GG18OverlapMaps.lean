import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18NormalCircle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus KnotNormalTwoFrame

def overlapToTube (K : Representative) : C(Overlap K,TubeOpen K) where
  toFun x := ⟨x.val,x.property.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def overlapCoordinates (K : Representative) (x : Overlap K) : Source :=
  (tubeCoordinates K (overlapToTube K x)).val

theorem overlapCoordinates_continuous (K : Representative) : Continuous (overlapCoordinates K) :=
  continuous_subtype_val.comp ((tubeHomeomorph K).symm.continuous.comp (overlapToTube K).continuous)

theorem overlapCoordinates_nonzero (K : Representative) (x : Overlap K) :
    (overlapCoordinates K x).2 ≠ 0 := by
  intro hz
  have hr := tubeCoordinates_readback K (overlapToTube K x)
  change tubeMap K (overlapCoordinates K x) = x.val at hr
  have he : tubeMap K (overlapCoordinates K x) = K (overlapCoordinates K x).1 := by
    change tubeMap K ((overlapCoordinates K x).1,(overlapCoordinates K x).2) = _
    rw [hz,tubeMap_zero]
  have hk : x.val ∈ Set.range K := ⟨(overlapCoordinates K x).1,he.symm.trans hr⟩
  have hx : x.val ∉ Set.range K := x.property.1
  exact hx hk

theorem tubePoint_not_knot (K : Representative) (y : Source)
    (hy : y ∈ tubeDomainOpen K) (hn : y.2 ≠ 0) : tubeMap K y ∉ Set.range K := by
  rintro ⟨s,hs⟩
  have h0 : (s,(0:E2)) ∈ tubeDomainOpen K := by
    change ‖(0:E2)‖ < tubeRadius K
    simpa using tubeRadius_pos K
  have he : tubeMap K y = tubeMap K (s,0) := by rw [tubeMap_zero]; exact hs.symm
  have hh := tubeMap_injOn K hy h0 he
  exact hn (congrArg Prod.snd hh)

/-- The intersection torus sits at half the actual original tube radius,
strictly inside the open cover intersection. The original exterior boundary
is reached by the retained radial exterior retraction, not conflated with it. -/
def overlapRadius (K : Representative) : ℝ := tubeRadius K / 2

theorem overlapRadius_pos (K : Representative) : 0 < overlapRadius K :=
  div_pos (tubeRadius_pos K) (by norm_num)

theorem overlapRadius_lt (K : Representative) : overlapRadius K < tubeRadius K := by
  dsimp [overlapRadius]
  linarith [tubeRadius_pos K]

def overlapTorusSource (K : Representative) (p : TorusSource) : ↑(tubeDomainOpen K) :=
  ⟨(p.1,overlapRadius K • circleCoordinates p.2),by
    change ‖overlapRadius K • circleCoordinates p.2‖ < tubeRadius K
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (overlapRadius_pos K),circleCoordinates_norm,mul_one]
    exact overlapRadius_lt K⟩

def torusInOverlap (K : Representative) : C(TorusSource,Overlap K) where
  toFun p := ⟨((tubeHomeomorph K) (overlapTorusSource K p)).val,by
    constructor
    · change ((tubeHomeomorph K) (overlapTorusSource K p)).val ∉ Set.range K
      rw [tubeHomeomorph_apply]
      exact tubePoint_not_knot K _ (overlapTorusSource K p).property
        (positive_circle_vector_ne_zero _ (overlapRadius_pos K) p.2)
    · exact ((tubeHomeomorph K) (overlapTorusSource K p)).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp
    apply (tubeHomeomorph K).continuous.comp
    exact (continuous_fst.prodMk
      ((circleCoordinates_contMDiff.continuous.comp continuous_snd).const_smul (overlapRadius K))).subtype_mk _

def normalCircleMap : C({v:E2 // v ≠ 0},Circle) :=
  ⟨fun v => normalDirection v.val v.property,normalDirection_continuous⟩

def overlapNormalSource (K : Representative) : C(Overlap K,{v:E2 // v ≠ 0}) where
  toFun x := ⟨(overlapCoordinates K x).2,overlapCoordinates_nonzero K x⟩
  continuous_toFun := (overlapCoordinates_continuous K).snd.subtype_mk _

def overlapLongitudeProjection (K : Representative) : C(Overlap K,Circle) :=
  ⟨fun x => (overlapCoordinates K x).1,(overlapCoordinates_continuous K).fst⟩

/-- Bundled composition keeps the actual typed maps explicit, without asking
 the elaborator to unfold the chosen original tubular homeomorphism. -/
def overlapProjection (K : Representative) : C(Overlap K,TorusSource) :=
  (overlapLongitudeProjection K).prodMk (normalCircleMap.comp (overlapNormalSource K))

theorem overlapCoordinates_torus (K : Representative) (p : TorusSource) :
    overlapCoordinates K (torusInOverlap K p) =
      (p.1,overlapRadius K • circleCoordinates p.2) := by
  change ((tubeHomeomorph K).symm ((tubeHomeomorph K) (overlapTorusSource K p))).val = _
  rw [(tubeHomeomorph K).symm_apply_apply]
  rfl

theorem overlapProjection_torus (K : Representative) (p : TorusSource) :
    overlapProjection K (torusInOverlap K p) = p := by
  apply Prod.ext
  · change (overlapCoordinates K (torusInOverlap K p)).1 = p.1
    rw [overlapCoordinates_torus]
  · change normalDirection (overlapCoordinates K (torusInOverlap K p)).2
      (overlapCoordinates_nonzero K (torusInOverlap K p)) = p.2
    simp only [overlapCoordinates_torus]
    exact normalDirection_positive_circle _ (overlapRadius_pos K) p.2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapCoordinates_nonzero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.torusInOverlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapProjection_torus
