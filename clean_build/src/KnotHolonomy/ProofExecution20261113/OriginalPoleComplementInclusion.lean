import KnotHolonomy.Family.DoubleTwistComplementInfinity
import KnotHolonomy.Dots.Development.SphereIntegration.ChartSmoothInverse

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Unknotting.SphereChart (euclideanCoordinates)
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Topology.BasedVanKampen

local notation "E" => EuclideanSpace ℝ (Fin 3)

namespace KnotHolonomy.ProofExecution20261113.OriginalPoleComplementInclusion

private abbrev readKnot (K : Representative) (p : S3) : ℝ → E :=
  fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))

private abbrev EuclideanComplement (K : Representative) (p : S3) : Set E :=
  (range (readKnot K p))ᶜ

private abbrev punctured (K : Representative) (p : S3) : Set (KnotComplement.Complement K) :=
  {q | (q : S3) ≠ p}

private theorem spatial_range (K : Representative) (p : S3) :
    range (readKnot K p) =
      range (fun z : Circle => euclideanCoordinates (rotatedChartInverse p (K z))) := by
  ext q
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨Circle.exp s, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s, rfl⟩

private theorem physical_chart_avoids (K : Representative) (p : S3)
    (_hK : ∀ z : Circle, K z ≠ p) (x : EuclideanComplement K p) :
    rotatedChart p (euclideanCoordinates.symm x.1) ∉ range K := by
  rintro ⟨z, hz⟩
  apply x.2
  rw [spatial_range]
  refine ⟨z, ?_⟩
  change euclideanCoordinates (rotatedChartInverse p (K z)) = x.1
  rw [hz, rotatedChart_left_inv, euclideanCoordinates.apply_symm_apply]

/-- The *actual* map associated with B4359's coordinate formula. Its source
omits the B4359 curve parametrized by Circle.exp, not a different chart knot. -/
private def poleComplementMap (K : Representative) (p : S3) (hK : ∀ z : Circle, K z ≠ p) :
    C(↥((range (fun s : ℝ => euclideanCoordinates
      (rotatedChartInverse p (K (Circle.exp s)))))ᶜ : Set E), KnotComplement.Complement K) where
  toFun x := ⟨rotatedChart p (euclideanCoordinates.symm x.1), physical_chart_avoids K p hK x⟩
  continuous_toFun := (((rotatedChart_contMDiff p).continuous.comp
    euclideanCoordinates.symm.continuous).comp continuous_subtype_val).subtype_mk _

private def puncturedHomeomorph (K : Representative) (p : S3) (hK : ∀ z : Circle, K z ≠ p) :
    (EuclideanComplement K p) ≃ₜ punctured K p where
  toFun x := ⟨poleComplementMap K p hK x, rotatedChart_ne_pole p _⟩
  invFun y := ⟨euclideanCoordinates (rotatedChartInverse p y.1.1), by
    intro hy
    rw [spatial_range] at hy
    obtain ⟨z, hz⟩ := hy
    apply y.1.2
    refine ⟨z, ?_⟩
    have h := euclideanCoordinates.injective hz
    have he := congrArg (rotatedChart p) h
    rwa [rotatedChart_right_inv p _ (hK z), rotatedChart_right_inv p _ y.2] at he⟩
  left_inv x := by
    apply Subtype.ext
    change euclideanCoordinates (rotatedChartInverse p
      (rotatedChart p (euclideanCoordinates.symm x.1))) = x.1
    rw [rotatedChart_left_inv, euclideanCoordinates.apply_symm_apply]
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    change rotatedChart p (euclideanCoordinates.symm
      (euclideanCoordinates (rotatedChartInverse p y.1.1))) = y.1.1
    rw [euclideanCoordinates.symm_apply_apply, rotatedChart_right_inv p _ y.2]
  continuous_toFun := (poleComplementMap K p hK).continuous.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    have hval : Continuous (fun y' : punctured K p => (y'.1 : S3)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hv : ContinuousAt (fun y' : punctured K p => (y'.1 : S3)) y := hval.continuousAt
    have hi :=
      ContinuousAt.comp_of_eq (f := fun y' : punctured K p => (y'.1 : S3)) (x := y)
        (rotatedChartInverse_contMDiffAt p y.1.1 y.2).continuousAt hv rfl
    exact ContinuousAt.comp_of_eq
      (f := rotatedChartInverse p ∘ fun y' : punctured K p => (y'.1 : S3)) (x := y)
      euclideanCoordinates.continuous.continuousAt hi rfl

private theorem spatial_joined (K : Representative) (p : S3) (hK : ∀ z : Circle, K z ≠ p)
    (a b : EuclideanComplement K p) : Joined a b := by
  let f : Circle → E := fun z => euclideanCoordinates (rotatedChartInverse p (K z))
  have hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f := fun z =>
    euclideanCoordinates.contDiff.contMDiff.contMDiffAt.comp z
      ((rotatedChartInverse_contMDiffAt p (K z) (hK z)).comp z K.contMDiff.contMDiffAt)
  have ha : a.1 ∉ range f := (spatial_range K p) ▸ a.2
  have hb : b.1 ∉ range f := (spatial_range K p) ▸ b.2
  obtain ⟨γ, hγ⟩ := KnotComplementPathConnected.euclidean_joinedIn hf ha hb
  have hm (t : unitInterval) : γ t ∈ EuclideanComplement K p := by
    change γ t ∉ range (readKnot K p)
    rw [spatial_range]
    exact hγ t
  exact ⟨{ toFun := fun t => ⟨γ t, hm t⟩
           continuous_toFun := γ.continuous.subtype_mk _
           source' := Subtype.ext γ.source
           target' := Subtype.ext γ.target }⟩

local instance : Fact (Module.finrank ℝ KnotHolonomy.Unknotting.SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private abbrev north := KnotHolonomy.Unknotting.SphereChart.northPole

/-- A sufficiently small actual cap at p avoids the same knot. Its missing-pole
overlap is identified with a simply connected E³ exterior, equivalently a
punctured coordinate ball. Only the cap models are imported, not any result
about the group of a different knot. -/
private theorem disjoint_cap (K : Representative) (p : S3) (hK : ∀ z : Circle, K z ≠ p) :
    ∃ V : Set (KnotComplement.Complement K), IsOpen V ∧
      punctured K p ∪ V = univ ∧ SimplyConnectedSpace V ∧
      SimplyConnectedSpace (punctured K p ∩ V : Set (KnotComplement.Complement K)) := by
  let U := punctured K p
  let rot := (sphereRotation (poleRotation p)).toHomeomorph
  have hn : rot north = p := poleRotation_sphere_north p
  have hnp (x : S3) : rot.symm x = north ↔ x = p := by
    constructor
    · intro h
      rw [← hn, ← h, rot.apply_symm_apply]
    · intro h
      rw [h, ← hn, rot.symm_apply_apply]
  let e := stereographic' 3 north
  let f : Circle → E := fun z => e (rot.symm (K z))
  have hs (z : Circle) : rot.symm (K z) ∈ e.source := by
    rw [show e.source = {north}ᶜ from stereographic'_source north, mem_compl_iff,
      mem_singleton_iff]
    exact fun h => hK z ((hnp (K z)).mp h)
  have hinner : Continuous (fun z : Circle => rot.symm (K z)) :=
    rot.symm.continuous.comp K.contMDiff.continuous
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr (fun z => ?_)
    have hi : ContinuousAt (fun z : Circle => rot.symm (K z)) z := hinner.continuousAt
    exact ContinuousAt.comp_of_eq (f := fun t : Circle => rot.symm (K t)) (x := z)
      (e.continuousAt (hs z)) hi rfl
  obtain ⟨R, hR, hb⟩ := (isCompact_range hf).isBounded.exists_pos_norm_le
  let V : Set (KnotComplement.Complement K) :=
    {q | rot.symm q.1 ∈ sphereInfinityCap R}
  have hV : IsOpen V := (infinityCap_isOpen R).preimage
    (rot.symm.continuous.comp continuous_subtype_val)
  have havoid (y : S3) (hy : y ∈ sphereInfinityCap R) : rot y ∉ range K := by
    rintro ⟨z, hz⟩
    have hzy : rot.symm (K z) = y :=
      (congrArg rot.symm hz).trans (rot.symm_apply_apply y)
    have hy' : e.symm (f z) ∈ sphereInfinityCap R :=
      ((e.left_inv (hs z)).trans hzy).symm ▸ hy
    have hlt := (north_inverse_mem_cap_iff R hR (f z)).mp hy'
    have hbounded : ‖f z‖ ≤ R := hb (f z) (show f z ∈ range f from ⟨z, rfl⟩)
    exact (not_lt_of_ge hbounded) hlt
  have hcover : U ∪ V = univ := by
    ext q
    apply iff_true_intro
    by_cases h : q.1 = p
    · exact Or.inr (show rot.symm q.1 ∈ sphereInfinityCap R by
        rw [(hnp q.1).mpr h]; exact north_mem_infinityCap R)
    · exact Or.inl h
  have hcap_pull (y : sphereInfinityCap R) :
      (⟨rot y.1, havoid y.1 y.2⟩ : KnotComplement.Complement K) ∈ V := by
    change rot.symm (rot y.1) ∈ sphereInfinityCap R
    rw [rot.symm_apply_apply]
    exact y.2
  have hov_pull (y : (sphereInfinityCap R ∩ NorthPatch : Set S3)) :
      (⟨rot y.1, havoid y.1 y.2.1⟩ : KnotComplement.Complement K) ∈ U ∩ V := by
    constructor
    · intro h
      exact y.2.2 (mem_singleton_iff.mpr
        ((rot.symm_apply_apply y.1).symm.trans ((hnp (rot y.1)).mpr h)))
    · exact hcap_pull ⟨y.1, y.2.1⟩
  let cap : V ≃ₜ sphereInfinityCap R :=
    { toFun := fun q => ⟨rot.symm q.1.1, q.2⟩
      invFun := fun y => ⟨⟨rot y.1, havoid y.1 y.2⟩, hcap_pull y⟩
      left_inv := fun q => Subtype.ext (Subtype.ext (rot.apply_symm_apply q.1.1))
      right_inv := fun q => Subtype.ext (rot.symm_apply_apply q.1)
      continuous_toFun := ((rot.symm.continuous.comp continuous_subtype_val).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have hrot : Continuous (fun y : sphereInfinityCap R => rot y.1) :=
          rot.continuous.comp continuous_subtype_val
        have hto : Continuous (fun y : sphereInfinityCap R =>
            (⟨rot y.1, havoid y.1 y.2⟩ : KnotComplement.Complement K)) :=
          hrot.subtype_mk (fun y => havoid y.1 y.2)
        exact hto.subtype_mk hcap_pull }
  let ov : (U ∩ V : Set (KnotComplement.Complement K)) ≃ₜ (sphereInfinityCap R ∩ NorthPatch : Set S3) :=
    { toFun := fun q => ⟨rot.symm q.1.1, q.2.2, fun h =>
        q.2.1 ((hnp q.1.1).mp (mem_singleton_iff.mp h))⟩
      invFun := fun y => ⟨⟨rot y.1, havoid y.1 y.2.1⟩, hov_pull y⟩
      left_inv := fun q => Subtype.ext (Subtype.ext (rot.apply_symm_apply q.1.1))
      right_inv := fun q => Subtype.ext (rot.symm_apply_apply q.1)
      continuous_toFun := ((rot.symm.continuous.comp continuous_subtype_val).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have hrot : Continuous (fun y : (sphereInfinityCap R ∩ NorthPatch : Set S3) => rot y.1) :=
          rot.continuous.comp continuous_subtype_val
        have hto : Continuous (fun y : (sphereInfinityCap R ∩ NorthPatch : Set S3) =>
            (⟨rot y.1, havoid y.1 y.2.1⟩ : KnotComplement.Complement K)) :=
          hrot.subtype_mk (fun y => havoid y.1 y.2.1)
        exact hto.subtype_mk hov_pull }
  let : ContractibleSpace (sphereInfinityCap R) := infinityCap_contractible R hR
  let : SimplyConnectedSpace {q : E // R < ‖q‖} := outsideBall_simplyConnected R hR
  exact ⟨V, hV, hcover, cap.toHomotopyEquiv.simplyConnectedSpace,
    (ov.trans (sphereCapNorthHomeomorph R hR)).toHomotopyEquiv.simplyConnectedSpace⟩

private theorem left_group_bijective {X : Type} [TopologicalSpace X]
    (U V : Set X) (p : X) (hp : p ∈ U ∩ V)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [PathConnectedSpace U] [SimplyConnectedSpace V] [SimplyConnectedSpace (U ∩ V : Set X)] :
    Bijective (FundamentalGroup.map (ambientMap U) (⟨p, hp.1⟩ : U)) := by
  let pU : U := ⟨p, hp.1⟩
  let pV : V := ⟨p, hp.2⟩
  let pI : (U ∩ V : Set X) := ⟨p, hp⟩
  let G := FundamentalGroup U pU
  let H := FundamentalGroup X p
  let i : G →* H := FundamentalGroup.map (ambientMap U) pU
  have compat {D : Type} [Group D] (f : G →* D) :
      f.comp (FundamentalGroup.map (leftMap U V) pI) =
      (1 : FundamentalGroup V pV →* D).comp (FundamentalGroup.map (rightMap U V) pI) := by
    ext g
    rw [show g = 1 from Subsingleton.elim _ _, map_one, map_one]
  obtain ⟨r, ⟨hr, _⟩, _⟩ := basedOpenCoverUniversal U V p hp hU hV hUV G
    (MonoidHom.id G) 1 (compat (MonoidHom.id G))
  obtain ⟨k, _, hk⟩ := basedOpenCoverUniversal U V p hp hU hV hUV H i 1 (compat i)
  have hid : MonoidHom.id H = k := hk _ (by
    constructor
    · rfl
    · ext g
      rw [show g = 1 from Subsingleton.elim _ _, map_one, map_one])
  have hleft (g : G) : r (i g) = g := DFunLike.congr_fun hr g
  have hir : i.comp r = k := hk _ (by
    constructor
    · ext g
      change i (r (i g)) = i g
      rw [hleft]
    · ext g
      rw [show g = 1 from Subsingleton.elim _ _, map_one, map_one])
  have hright (g : H) : i (r g) = g := DFunLike.congr_fun (hir.trans hid.symm) g
  exact ⟨fun _ _ h => (hleft _).symm.trans ((congrArg r h).trans (hleft _)),
    fun g => ⟨r g, hright g⟩⟩

/-- The literal complement map for the original knot and pole induces a
fundamental-group isomorphism at every B4359 basepoint. The change of basepoint
uses the constructed complement path and its very image under the inclusion. -/
theorem actual_pole_complement_map_pi1_bijective :
  ∀ (K : Representative) (p : S3) (_hK : ∀ z : Circle, K z ≠ p),
    let U : Set E :=
      (range (fun s : ℝ => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))))ᶜ
    ∃ j : C(U, KnotComplement.Complement K),
      (∀ x : U, (j x : S3) = rotatedChart p (euclideanCoordinates.symm x.1)) ∧
      (∀ a : U, Bijective (FundamentalGroup.map j a)) := by
  intro K p hK
  refine ⟨poleComplementMap K p hK, fun _ => rfl, ?_⟩
  intro a
  let U := punctured K p
  let F := puncturedHomeomorph K p hK
  let j := poleComplementMap K p hK
  let : PathConnectedSpace (EuclideanComplement K p) :=
    ⟨⟨a⟩, spatial_joined K p hK⟩
  let : PathConnectedSpace U := F.pathConnectedSpace
  obtain ⟨V, hv, hcov, hVS, hUS⟩ := disjoint_cap K p hK
  let : SimplyConnectedSpace V := hVS
  let : SimplyConnectedSpace (U ∩ V : Set (KnotComplement.Complement K)) := hUS
  obtain ⟨q⟩ := (inferInstance : Nonempty (U ∩ V : Set (KnotComplement.Complement K)))
  let bU : U := ⟨q.1, q.2.1⟩
  let i := ambientMap U
  let w : Path (F a) bU := PathConnectedSpace.somePath _ _
  have hb := left_group_bijective U V q.1 q.2
    (isClosed_singleton.isOpen_compl.preimage continuous_subtype_val) hv hcov
  let iB := MulEquiv.ofBijective (FundamentalGroup.map i bU) hb
  let eU := FundamentalGroup.fundamentalGroupMulEquivOfPath w
  let eX := FundamentalGroup.fundamentalGroupMulEquivOfPath (w.map i.continuous)
  let e := (eU.trans iB).trans eX.symm
  have he (g : FundamentalGroup U (F a)) : e g = FundamentalGroup.map i (F a) g := by
    change eX.symm (FundamentalGroup.map i bU (eU g)) = _
    rw [show FundamentalGroup.map i bU (eU g) = eX (FundamentalGroup.map i (F a) g)
      from basedPathTransport_map i w g]
    exact eX.symm_apply_apply _
  let all := (KnotComplement.groupEquivOfHomeomorph F a).trans e
  have hall (g : FundamentalGroup (EuclideanComplement K p) a) : all g = FundamentalGroup.map j a g := by
    change e (KnotComplement.groupEquivOfHomeomorph F a g) = _
    rw [he, KnotComplement.groupEquivOfHomeomorph_apply]
    change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map g ⟨F, F.continuous⟩) i = _
    rw [← Path.Homotopic.Quotient.map_comp]
    rfl
  have hfun : (all : FundamentalGroup (EuclideanComplement K p) a →
      FundamentalGroup (KnotComplement.Complement K) (j a)) =
      FundamentalGroup.map j a := funext hall
  exact hfun ▸ all.bijective

end KnotHolonomy.ProofExecution20261113.OriginalPoleComplementInclusion
