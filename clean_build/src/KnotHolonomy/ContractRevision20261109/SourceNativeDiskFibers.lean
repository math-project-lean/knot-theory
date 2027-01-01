import KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover

/-!
Every literal fibre of the original radius-preserving q_n on the SAME
bounded punctured disk has exactly n points. The product fibre fixes the
actual cap coordinate and has the same explicit Fin n parametrization.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceNativeDiskFibers
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceNativeProductAngleCover SourceNativeAngleCoverDeck

theorem nativeDiskDeck_ne_zero (n : ℕ) (i : Fin n) {r : ℝ} (v : puncturedNativeDisk r) :
    nativeDeckPower n i v.val≠0 := by
  intro h
  have hn := nativeDeckPower_norm n i v.val
  rw [h,norm_zero] at hn
  exact (norm_ne_zero_iff.mpr v.property.1) hn.symm

def nativeDiskDeckPoint (n : ℕ) (i : Fin n) {r : ℝ} (v : puncturedNativeDisk r) :
    puncturedNativeDisk r :=
  ⟨nativeDeckPower n i v.val,nativeDiskDeck_ne_zero n i v,
    by rw [nativeDeckPower_norm];exact v.property.2⟩

def nativeDiskFiberOverCoverEquiv (n : ℕ) (hn : 0<n) (r : ℝ) (v : puncturedNativeDisk r) :
    Fin n ≃ nativeDiskCover n r ⁻¹' {nativeDiskCover n r v} :=
  Equiv.ofBijective (fun i =>
    ⟨nativeDiskDeckPoint n i v,Subtype.ext (nativeDeckPower_cover n hn i v.val)⟩) (by
      constructor
      · intro i j h
        apply nativeDeckPower_injective_index n hn v.val v.property.1
        exact congrArg (fun u : nativeDiskCover n r ⁻¹' {nativeDiskCover n r v} => u.val.val) h
      · intro u
        have he : coverMap n u.val.val=coverMap n v.val := congrArg Subtype.val u.property
        obtain ⟨i,hi⟩ := (actualAngleCover_fiber_iff_deck n hn u.val.val v.val v.property.1).mp he
        exact ⟨i,Subtype.ext (Subtype.ext hi.symm)⟩)

def nativeDiskFiberEquiv (n : ℕ) (hn : 0<n) (r : ℝ) (w : puncturedNativeDisk r) :
    Fin n ≃ nativeDiskCover n r ⁻¹' {w} :=
  let v := Classical.choose (nativeDiskCover_surjective n hn r w)
  let hv := Classical.choose_spec (nativeDiskCover_surjective n hn r w)
  (nativeDiskFiberOverCoverEquiv n hn r v).trans (Homeomorph.setCongr (by rw [hv])).toEquiv

def nativeProductFiberNormalEquiv (A : Type*) [TopologicalSpace A] (n : ℕ) (r : ℝ)
    (b : A × puncturedNativeDisk r) :
    nativeProductDiskCover A n r ⁻¹' {b} ≃ nativeDiskCover n r ⁻¹' {b.2} where
  toFun a := ⟨a.val.2,congrArg Prod.snd a.property⟩
  invFun v := ⟨(b.1,v.val),Prod.ext rfl v.property⟩
  left_inv a := Subtype.ext (Prod.ext (congrArg Prod.fst a.property).symm rfl)
  right_inv v := rfl

def nativeProductDiskFiberEquiv (A : Type*) [TopologicalSpace A] (n : ℕ) (hn : 0<n) (r : ℝ)
    (b : A × puncturedNativeDisk r) : Fin n ≃ nativeProductDiskCover A n r ⁻¹' {b} :=
  (nativeDiskFiberEquiv n hn r b.2).trans (nativeProductFiberNormalEquiv A n r b).symm

theorem nativeProductDiskFiber_card (A : Type*) [TopologicalSpace A] (n : ℕ) (hn : 0<n) (r : ℝ)
    (b : A × puncturedNativeDisk r) : Nat.card (nativeProductDiskCover A n r ⁻¹' {b})=n := by
  rw [←Nat.card_congr (nativeProductDiskFiberEquiv A n hn r b),Nat.card_fin]

theorem nativeProductDiskFiber_finite (A : Type*) [TopologicalSpace A] (n : ℕ) (hn : 0<n) (r : ℝ)
    (b : A × puncturedNativeDisk r) : Finite (nativeProductDiskCover A n r ⁻¹' {b}) :=
  Finite.of_equiv (Fin n) (nativeProductDiskFiberEquiv A n hn r b)

#print axioms nativeDiskFiberEquiv
#print axioms nativeProductDiskFiberEquiv
#print axioms nativeProductDiskFiber_card
end KnotHolonomy.ContractRevision20261109.SourceNativeDiskFibers
