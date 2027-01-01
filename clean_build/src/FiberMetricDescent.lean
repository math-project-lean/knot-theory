import FiniteDeckOrbitDistance
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {M B : Type*}
theorem fiberDistance_congr (f : M → B) (δ : M → M → ENNReal)
    (hz : ∀ a b,δ a b=0 ↔ f a=f b) (tri : ∀ a b c,δ a c≤δ a b+δ b c)
    {a a' b b' : M} (ha : f a=f a') (hb : f b=f b') : δ a b=δ a' b' := by
  have one {u u' v v' : M} (hu : f u=f u') (hv : f v'=f v) : δ u v≤δ u' v' := by
    calc δ u v ≤ δ u u'+δ u' v := tri _ _ _
         _ = δ u' v := by rw [(hz _ _).mpr hu,zero_add]
         _ ≤ δ u' v'+δ v' v := tri _ _ _
         _ = δ u' v' := by rw [(hz _ _).mpr hv,add_zero]
  exact le_antisymm (one ha hb.symm) (one ha.symm hb)

/-- A genuine extended metric on the prescribed codomain, not a quotient type. -/
@[instance_reducible] def metricOnFiberImage (f : M → B) (hf : Surjective f)
    (δ : M → M → ENNReal) (hz : ∀ a b,δ a b=0 ↔ f a=f b)
    (sym : ∀ a b,δ a b=δ b a) (tri : ∀ a b c,δ a c≤δ a b+δ b c) : EMetricSpace B where
  edist a b := δ (hf a).choose (hf b).choose
  edist_self a := (hz _ _).mpr rfl
  edist_comm _ _ := sym _ _
  edist_triangle _ _ _ := tri _ _ _
  eq_of_edist_eq_zero {a b} e := (hf a).choose_spec.symm.trans (((hz _ _).mp e).trans (hf b).choose_spec)

theorem metricOnFiberImage_pullback (f : M → B) (hf : Surjective f)
    (δ : M → M → ENNReal) (hz : ∀ a b,δ a b=0 ↔ f a=f b)
    (sym : ∀ a b,δ a b=δ b a) (tri : ∀ a b c,δ a c≤δ a b+δ b c) (a b : M) :
    (metricOnFiberImage f hf δ hz sym tri).edist (f a) (f b)=δ a b :=
  fiberDistance_congr f δ hz tri (hf (f a)).choose_spec (hf (f b)).choose_spec

theorem attainedOrbit_projected_balls (f : M → B) (hf : Surjective f) (n : ℕ) (hn : 0<n)
    (T : M → M) (ρ : M → M → ENNReal)
    (hT : ∀ j b,f (T^[j] b)=f b) (D : EMetricSpace B)
    (pull : ∀ a b,D.edist (f a) (f b)=finiteDeckDistance n T ρ a b)
    (a : M) (r : ENNReal) :
    f '' {b | ρ a b < r} = {y | D.edist (f a) y < r} ∧
    f '' {b | ρ a b ≤ r} = {y | D.edist (f a) y ≤ r} := by
  have le (b : M) : D.edist (f a) (f b) ≤ ρ a b := by
    rw [pull]
    exact iInf_le (fun j : Fin n => ρ a (T^[j.val] b)) (⟨0,hn⟩ : Fin n)
  have lift (y : B) : ∃ b,f b=y ∧ ρ a b=D.edist (f a) y := by
    obtain ⟨b,rfl⟩ := hf y
    obtain ⟨j,hj⟩ := finiteDeckDistance_attained n hn T ρ a b
    exact ⟨T^[j.val] b,hT _ _, hj.symm.trans (pull a b).symm⟩
  constructor
  · ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (le b).trans_lt hb
    · intro hy
      obtain ⟨b,hb,hρ⟩ := lift y
      exact ⟨b,show ρ a b < r by rw [hρ]; exact hy,hb⟩
  · ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (le b).trans hb
    · intro hy
      obtain ⟨b,hb,hρ⟩ := lift y
      exact ⟨b,show ρ a b ≤ r by rw [hρ]; exact hy,hb⟩
#print axioms attainedOrbit_projected_balls
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
