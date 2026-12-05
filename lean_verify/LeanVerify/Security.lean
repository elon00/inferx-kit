import LeanVerify.Invariants
namespace LeanVerify
theorem inferx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : inferx_kitMint st amt val = none := by
  simp [inferx_kitMint, hLock]

theorem inferx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * inferx_kitUnitCostWei) : inferx_kitMint st amt val = none := by
  unfold inferx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem inferx_kit_zero_owner_rejected (st : ContractState) :
    inferx_kitAcceptOwner st 0 = none := by
  simp [inferx_kitAcceptOwner]
end LeanVerify
