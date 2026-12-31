import KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint

/-! Actual fixed-basepoint
homotopy and map identities for the next two-puncture annex decomposition. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (b : X) (c : Y) (f g : C(X, Y)) (hf : f b = c) (hg : g b = c)

/-- Actual endpoint-relative loop homotopy obtained from an actual based homotopy. -/
def basedMappedLoopHomotopy (H : f.Homotopy g)
    (hH : ∀ t : unitInterval, H (t, b) = c) (p : Path b b) :
    ((p.map f.continuous).cast hf.symm hf.symm).Homotopy
      ((p.map g.continuous).cast hg.symm hg.symm) where
  toFun ts := H (ts.1, p ts.2)
  continuous_toFun := H.continuous.comp
    (continuous_fst.prodMk (p.continuous.comp continuous_snd))
  map_zero_left s := H.apply_zero (p s)
  map_one_left s := H.apply_one (p s)
  prop' t s hs := by
    rcases mem_insert_iff.mp hs with hs0 | hs1
    · subst s
      change H (t, p 0) = f (p 0)
      rw [p.source, hf]
      exact hH t
    · have hs1' : s = 1 := mem_singleton_iff.mp hs1
      subst s
      change H (t, p 1) = f (p 1)
      rw [p.target, hf]
      exact hH t

/-- A proved fixed-basepoint homotopy gives equality of the actual induced maps. -/
theorem mapOfEq_homotopy_eq (H : f.Homotopy g)
    (hH : ∀ t : unitInterval, H (t, b) = c) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  apply MonoidHom.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk ((p.map f.continuous).cast hf.symm hf.symm) =
    Path.Homotopic.Quotient.mk ((p.map g.continuous).cast hg.symm hg.symm)
  exact Quotient.sound ⟨basedMappedLoopHomotopy b c f g hf hg H hH p⟩

/-- Actual based induced maps compose with the actual endpoint equality. -/
theorem mapOfEq_comp (d : Z) (k : C(Y, Z)) (hk : k c = d) :
    FundamentalGroup.mapOfEq (k.comp f) ((congrArg k hf).trans hk) =
      (FundamentalGroup.mapOfEq k hk).comp (FundamentalGroup.mapOfEq f hf) := by
  apply MonoidHom.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
    ((p.map (k.comp f).continuous).cast ((congrArg k hf).trans hk).symm
      ((congrArg k hf).trans hk).symm) =
    Path.Homotopic.Quotient.mk
      ((((p.map f.continuous).cast hf.symm hf.symm).map k.continuous).cast hk.symm hk.symm)
  rfl

/-- The actual based identity map induces the identity homomorphism. -/
theorem mapOfEq_id :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) (show (ContinuousMap.id X) b = b from rfl) =
      MonoidHom.id (FundamentalGroup X b) := by
  apply MonoidHom.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk (p.map continuous_id) = Path.Homotopic.Quotient.mk p
  rw [Path.map_id]


/-- Endpoint equality `rfl` introduces no extra transport in the actual map. -/
theorem mapOfEq_rfl :
    FundamentalGroup.mapOfEq f (show f b = f b from rfl) = FundamentalGroup.map f b := by
  apply MonoidHom.ext
  intro q
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- Actual continuous quasi-inverses with a proved based homotopy split their
actual fundamental-group maps; no group inverse is assumed. -/
theorem mapOfEq_leftInverse (k : C(Y, X)) (hk : k c = b)
    (H : (k.comp f).Homotopy (ContinuousMap.id X))
    (hH : ∀ t : unitInterval, H (t, b) = b) :
    Function.LeftInverse (FundamentalGroup.mapOfEq k hk) (FundamentalGroup.mapOfEq f hf) := by
  have he := mapOfEq_homotopy_eq (b := b) (c := b) (f := k.comp f)
    (g := ContinuousMap.id X) (hf := (congrArg k hf).trans hk) (hg := rfl) H hH
  rw [mapOfEq_comp (b := b) (c := c) (f := f) (hf := hf) (d := b) (k := k) (hk := hk),
    mapOfEq_id (b := b)] at he
  intro q
  exact congrArg (fun h => h q) he

/-- Actual continuous maps and actual based homotopies yield a based-group
isomorphism with both directions explicitly induced by those maps. -/
def basedGroupEquiv (k : C(Y, X)) (hk : k c = b)
    (Hkf : (k.comp f).Homotopy (ContinuousMap.id X))
    (Hfk : (f.comp k).Homotopy (ContinuousMap.id Y))
    (hHkf : ∀ t : unitInterval, Hkf (t, b) = b)
    (hHfk : ∀ t : unitInterval, Hfk (t, c) = c) :
    FundamentalGroup X b ≃* FundamentalGroup Y c where
  toFun := FundamentalGroup.mapOfEq f hf
  invFun := FundamentalGroup.mapOfEq k hk
  left_inv := mapOfEq_leftInverse b c f hf k hk Hkf hHkf
  right_inv := mapOfEq_leftInverse c b k hk f hf Hfk hHfk
  map_mul' p q := map_mul (FundamentalGroup.mapOfEq f hf) p q


/-- A pointwise path property is preserved by actual path concatenation. -/
theorem pathProperty_trans {W : Type*} [TopologicalSpace W] (P : W → Prop)
    {u v w : W} (p : Path u v) (q : Path v w)
    (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) : ∀ t, P (p.trans q t) := by
  intro t
  have ht : p.trans q t ∈ Set.range (p.trans q) := ⟨t, rfl⟩
  rw [Path.trans_range] at ht
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact hp s
  · rw [← hs]
    exact hq s

theorem pathProperty_symm {W : Type*} [TopologicalSpace W] (P : W → Prop)
    {u v : W} (p : Path u v) (hp : ∀ t, P (p t)) : ∀ t, P (p.symm t) := by
  intro t
  exact hp (unitInterval.symm t)

end KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps




