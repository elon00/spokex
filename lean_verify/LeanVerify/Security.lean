import LeanVerify.Invariants
namespace LeanVerify
theorem spokex_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : spokexMint st amt val = none := by
  simp [spokexMint, hLock]

theorem spokex_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * spokexUnitCostWei) : spokexMint st amt val = none := by
  unfold spokexMint
  simp [Nat.not_le_of_lt hUnder]

theorem spokex_zero_owner_rejected (st : ContractState) :
    spokexAcceptOwner st 0 = none := by
  simp [spokexAcceptOwner]
end LeanVerify
