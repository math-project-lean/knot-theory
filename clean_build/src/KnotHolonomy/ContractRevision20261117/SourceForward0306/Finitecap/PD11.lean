import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CapSquare
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap PD07Reentry1056

namespace PD11
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- This formula is deduced from the literal cap square; it is not used
to define either the physical cap or the PD08 compact cap. -/
theorem originalPhysicalCap_transport
    (A : (dualQ (actualCapPair x d n hn)).homology 2) :
    originalPhysicalCap x d n hn A =
      (originalInteriorHomologyMap x d n hn 2).hom
        (PD10.originalInteriorD2 x d n hn ((originalCollarExcision x d n hn 2).symm A)) := by
  have h := originalPhysicalCap_collar_square x d n hn
    ((originalCollarExcision x d n hn 2).symm A)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- The underlying function is the original rational relative-class cap,
with linearity now certified by the actual PD10 map and the proved square. -/
def originalPhysicalCapLinear :
    (dualQ (actualCapPair x d n hn)).homology 2 →ₗ[ℚ]
      (awQChains (capTop x d n)).homology 2 where
  toFun := originalPhysicalCap x d n hn
  map_add' A B := by simp only [originalPhysicalCap_transport,map_add]
  map_smul' c A := by simp only [originalPhysicalCap_transport,map_smul,RingHom.id_apply]

theorem originalPhysicalCap_bijective : Bijective (originalPhysicalCap x d n hn) := by
  have he : originalPhysicalCap x d n hn =
      (originalInteriorHomologyIso x d n hn 2).toLinearEquiv ∘
        PD10.originalInteriorD2 x d n hn ∘ (originalCollarExcision x d n hn 2).symm :=
    funext (originalPhysicalCap_transport x d n hn)
  rw [he]
  exact (originalInteriorHomologyIso x d n hn 2).toLinearEquiv.bijective.comp
    ((PD10.originalInteriorD2 x d n hn).bijective.comp
      (originalCollarExcision x d n hn 2).symm.bijective)

/-- D_F is literally cap by the retained physical [F,B], and its
bijectivity comes from the signed finite-cover PD10 result. -/
def originalPhysicalDuality :
    (dualQ (actualCapPair x d n hn)).homology 2 ≃ₗ[ℚ]
      (awQChains (capTop x d n)).homology 2 :=
  LinearEquiv.ofBijective (originalPhysicalCapLinear x d n hn)
    (originalPhysicalCap_bijective x d n hn)

theorem originalPhysicalDuality_class
    (A : (dualQ (actualCapPair x d n hn)).homology 2) :
    originalPhysicalDuality x d n hn A =
      capH24 (actualCapPair x d n hn) A (originalRelativeFundamentalClass x d n hn) := rfl

theorem originalPhysicalDuality_left :
    LeftInverse (originalPhysicalDuality x d n hn).symm (originalPhysicalCap x d n hn) :=
  (originalPhysicalDuality x d n hn).left_inv

theorem originalPhysicalDuality_right :
    RightInverse (originalPhysicalDuality x d n hn).symm (originalPhysicalCap x d n hn) :=
  (originalPhysicalDuality x d n hn).right_inv

theorem originalPhysicalDuality_square
    (a : compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff 2) :
    originalPhysicalDuality x d n hn (originalCollarExcision x d n hn 2 a) =
      (originalInteriorHomologyIso x d n hn 2).toLinearEquiv
        (PD10.originalInteriorD2 x d n hn a) :=
  originalPhysicalCap_collar_square x d n hn a

/-- Retain the original complex differential-form SC08 chain, forgetting,
and connecting certificate in its own exact coefficient convention. -/
theorem originalSC08_certificate :
    SC08Cert x d n hn (actualSC08Data x d n hn).chain
      (actualSC08Data x d n hn).equivalence (actualSC08Data x d n hn).boundaryConnecting :=
  (actualSC08Data x d n hn).certificate
end PD11

/-- Original PD11: actual singular collar excision and inclusion,
physical relative cap, exact square, literal forgetting, and the original
SC08 form certificate. No global duality premise is a field. -/
structure PD11Data : Prop where
  collar_excision (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    LeftInverse (PD11.originalCollarExcision x d n hn 2).symm
      (PD11.originalCollarExcision x d n hn 2) ∧
    RightInverse (PD11.originalCollarExcision x d n hn 2).symm
      (PD11.originalCollarExcision x d n hn 2)
  ordinary_inclusion (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    (PD11.originalInteriorHomologyIso x d n hn 2).hom ≫
        (PD11.originalInteriorHomologyIso x d n hn 2).inv = 𝟙 _ ∧
    (PD11.originalInteriorHomologyIso x d n hn 2).inv ≫
        (PD11.originalInteriorHomologyIso x d n hn 2).hom = 𝟙 _
  physical_inverse (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    LeftInverse (PD11.originalPhysicalDuality x d n hn).symm (PD11.originalPhysicalCap x d n hn) ∧
    RightInverse (PD11.originalPhysicalDuality x d n hn).symm (PD11.originalPhysicalCap x d n hn)
  physical_class (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (A : (dualQ (actualCapPair x d n hn)).homology 2) :
    PD11.originalPhysicalDuality x d n hn A =
      capH24 (actualCapPair x d n hn) A (PD11.originalRelativeFundamentalClass x d n hn)
  cap_square (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (a : compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2) :
    PD11.originalPhysicalDuality x d n hn (PD11.originalCollarExcision x d n hn 2 a) =
      (PD11.originalInteriorHomologyIso x d n hn 2).toLinearEquiv
        (PD10.originalInteriorD2 x d n hn a)
  forget_square (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (a : compactSupportCohomology (TopCat.of (PD11.OriginalInterior x d n hn)) coeff 2) :
    (TopCat.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (TopCat.ofHom (PD11.originalInteriorInclusion x d n hn)) 2).hom
      (((actualCapPair x d n hn).singularCohomologyπ coeff ℚ coeff 2).hom
        (PD11.originalCollarExcision x d n hn 2 a)) = PD11.originalCompactForget x d n hn 2 a
  sc08_original (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    SC08Cert x d n hn (actualSC08Data x d n hn).chain
      (actualSC08Data x d n hn).equivalence (actualSC08Data x d n hn).boundaryConnecting

namespace PD11
theorem actual : PD11Data := by
  constructor
  · intro x d n hn
    exact ⟨(originalCollarExcision x d n hn 2).left_inv,
      (originalCollarExcision x d n hn 2).right_inv⟩
  · intro x d n hn
    exact ⟨originalInteriorHomology_left x d n hn 2,originalInteriorHomology_right x d n hn 2⟩
  · intro x d n hn
    exact ⟨originalPhysicalDuality_left x d n hn,originalPhysicalDuality_right x d n hn⟩
  · exact originalPhysicalDuality_class
  · exact originalPhysicalDuality_square
  · intro x d n hn
    exact originalCollarExcision_forget x d n hn 2
  · exact originalSC08_certificate

#print axioms originalPhysicalCap_bijective
#print axioms originalPhysicalDuality
#print axioms actual
end PD11
end KnotHolonomy.ContractRevision20261117.SourceForward0306
